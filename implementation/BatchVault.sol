// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {SourceMembership} from "./CometConsensusWriter.sol";

interface IIntegratedComet {
    function chainID() external view returns (bytes memory);
    function freshRoot(uint64 height) external view returns (bytes32);
}

interface IIntegratedVoucher {
    function balanceOf(address holder) external view returns (uint256);
    function transfer(address holder, uint256 amount) external returns (bool);
}

interface IPoseidonTwo { function poseidon(uint256[2] calldata values) external pure returns (uint256); }
interface IPoseidonFour { function poseidon(uint256[4] calldata values) external pure returns (uint256); }
interface IBatchGroth {
    function verifyProof(uint256[2] calldata a, uint256[2][2] calldata b, uint256[2] calldata c,
        uint256[4] calldata publicValues) external view returns (bool);
}

/// Same original-voucher vault and once state for source-root claims, full-tree
/// replay, a Groth16 batch, and a source-seal payment before batch proof creation.
/// The source-root arm deliberately requires no redundant Groth16 proof.
contract IntegratedBatchVault {
    uint256 public constant FIELD = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
    struct Batch {
        uint256 scope;
        uint256 root;
        uint256 count;
        uint256 nominal;
        uint256 paid;
        uint256 claims;
        bool committed;
        uint8 mode;
    }
    struct Order { uint256 key; address recipient; uint64 amount; }

    IIntegratedComet public immutable client;
    IIntegratedVoucher public immutable token;
    IPoseidonTwo public immutable hashTwo;
    IPoseidonFour public immutable hashFour;
    bytes32 public immutable sourceChain;
    bytes32 public immutable originAsset;
    bytes32 public immutable targetAsset;
    mapping(uint256 => IBatchGroth) public verifiers;
    mapping(uint64 => Batch) public batches;
    mapping(uint256 => bool) public paid;
    uint256 public totalPaid;

    event BatchCommitted(uint64 indexed batchId, uint8 mode, uint256 root, uint256 count, uint256 nominal);
    event OriginalVoucherPaid(uint64 indexed batchId, uint256 indexed key, address indexed recipient,
        uint256 amount, bool fast);

    constructor(IIntegratedComet source, string memory originDenom, string memory targetDenom,
        IPoseidonTwo two, IPoseidonFour four, IBatchGroth v64, IBatchGroth v256, IBatchGroth v1000)
    {
        require(address(source).code.length != 0 && address(two).code.length != 0
            && address(four).code.length != 0, "integrated contracts");
        client = source;
        sourceChain = sha256(source.chainID());
        originAsset = sha256(bytes(originDenom));
        targetAsset = sha256(bytes(targetDenom));
        token = IIntegratedVoucher(voucherAddress(bytes(targetDenom)));
        hashTwo = two;
        hashFour = four;
        verifiers[64] = v64;
        verifiers[256] = v256;
        verifiers[1000] = v1000;
    }

    function voucherAddress(bytes memory denom) private pure returns (address) {
        require(denom.length == 68 && bytes4(denom) == bytes4("ibc/"), "IBC denomination");
        uint160 value;
        for (uint256 i = 4; i < denom.length; ++i) {
            uint8 digit = uint8(denom[i]);
            require((digit >= 48 && digit <= 57) || (digit >= 65 && digit <= 70), "denomination hex");
            if (i >= 28) value = (value << 4) | uint160(digit <= 57 ? digit - 48 : digit - 55);
        }
        require(value != 0, "denomination address");
        return address(value);
    }

    function scopeFor(uint64 batchId) public view returns (uint256) {
        return uint256(sha256(abi.encode(sourceChain, originAsset, block.chainid,
            uint256(uint160(address(this))), uint256(uint160(address(token))), uint256(batchId)))) % FIELD;
    }

    function leaf(uint256 scope, Order memory order) public view returns (uint256) {
        return hashFour.poseidon([scope, order.key, uint256(uint160(order.recipient)), uint256(order.amount)]);
    }

    function readBatch(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof)
        private view returns (uint256[6] memory record)
    {
        require(keccak256(proof.key) == keccak256(bytes.concat(bytes("eos/batch/v1/"), bytes8(batchId))), "batch key");
        SourceMembership.verify(client.freshRoot(height), "protection", proof);
        require(proof.value.length == 6 * 32, "batch record");
        record = abi.decode(proof.value, (uint256[6]));
        require(record[0] == scopeFor(batchId) && record[1] < FIELD
            && (record[2] == 64 || record[2] == 256 || record[2] == 1000)
            && record[3] != 0 && record[3] < FIELD && record[4] == block.chainid
            && record[5] == uint160(address(this)), "batch authority");
    }

    function commit(uint64 batchId, uint256[6] memory record, uint8 mode) private {
        Batch storage batch = batches[batchId];
        require(!batch.committed && batch.paid <= record[3], "batch state");
        batch.scope = record[0];
        batch.root = record[1];
        batch.count = record[2];
        batch.nominal = record[3];
        batch.committed = true;
        batch.mode = mode;
        emit BatchCommitted(batchId, mode, record[1], record[2], record[3]);
    }

    // Strong baseline: the native source already authenticated a legal payment
    // root. Requiring a proof of the same root here would add redundant work.
    function commitSourceRoot(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof) external {
        commit(batchId, readBatch(height, batchId, proof), 0);
    }

    function commitDirect(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof,
        Order[] calldata orders) external
    {
        uint256[6] memory record = readBatch(height, batchId, proof);
        require(orders.length == record[2], "actual batch width");
        uint256 size = 1;
        while (size < orders.length) size <<= 1;
        uint256[] memory nodes = new uint256[](2 * size);
        uint256 nominal;
        for (uint256 i; i < orders.length; ++i) {
            require(orders[i].key < FIELD && orders[i].recipient != address(0)
                && orders[i].recipient != address(this) && orders[i].amount != 0, "original order");
            nodes[size + i] = leaf(record[0], orders[i]);
            nominal += orders[i].amount;
        }
        for (uint256 i = size - 1; i != 0; --i) {
            nodes[i] = hashTwo.poseidon([nodes[2 * i], nodes[2 * i + 1]]);
        }
        require(nodes[1] == record[1] && nominal == record[3], "full original batch");
        commit(batchId, record, 1);
    }

    function commitGroth(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof,
        uint256[2] calldata a, uint256[2][2] calldata b, uint256[2] calldata c) external
    {
        uint256[6] memory record = readBatch(height, batchId, proof);
        IBatchGroth verifier = verifiers[record[2]];
        require(address(verifier).code.length != 0, "actual-width verifier");
        require(verifier.verifyProof(a, b, c, [record[1], record[0], record[3], record[2]]), "batch proof");
        commit(batchId, record, 2);
    }

    function payFast(uint64 height, uint64 batchId, uint64 index,
        SourceMembership.Proof calldata orderProof) external
    {
        require(index < 1000 && keccak256(orderProof.key) == keccak256(bytes.concat(
            bytes("eos/order/v1/"), bytes8(batchId), bytes8(index))), "order key");
        SourceMembership.verify(client.freshRoot(height), "protection", orderProof);
        require(orderProof.value.length == 4 * 32, "order record");
        uint256[4] memory encoded = abi.decode(orderProof.value, (uint256[4]));
        require(encoded[0] == scopeFor(batchId) && encoded[1] < FIELD && encoded[2] != 0
            && encoded[2] < 1 << 160 && encoded[3] != 0 && encoded[3] <= type(uint64).max, "original seal");
        pay(batchId, Order(encoded[1], address(uint160(encoded[2])), uint64(encoded[3])), true);
    }

    function claim(uint64 batchId, uint64 index, Order calldata order, uint256[] calldata siblings) external {
        Batch storage batch = batches[batchId];
        require(batch.committed && index < batch.count && order.key < FIELD
            && order.recipient != address(0) && order.recipient != address(this) && order.amount != 0, "claim order");
        uint256 size = 1;
        uint256 depth;
        while (size < batch.count) { size <<= 1; ++depth; }
        require(siblings.length == depth, "actual claim depth");
        uint256 current = leaf(batch.scope, order);
        uint256 position = index;
        for (uint256 level; level < depth; ++level) {
            require(siblings[level] < FIELD, "claim field");
            current = position & 1 == 0
                ? hashTwo.poseidon([current, siblings[level]])
                : hashTwo.poseidon([siblings[level], current]);
            position >>= 1;
        }
        require(current == batch.root, "original claim membership");
        pay(batchId, order, false);
    }

    function pay(uint64 batchId, Order memory order, bool fast) private {
        require(!paid[order.key] && order.recipient != address(this), "original payment state");
        uint256 beforeVault = token.balanceOf(address(this));
        uint256 beforeRecipient = token.balanceOf(order.recipient);
        require(beforeVault >= order.amount, "original voucher funding");
        paid[order.key] = true;
        totalPaid += order.amount;
        batches[batchId].paid += order.amount;
        ++batches[batchId].claims;
        require(token.transfer(order.recipient, order.amount), "original voucher transfer");
        require(token.balanceOf(address(this)) == beforeVault - order.amount
            && token.balanceOf(order.recipient) == beforeRecipient + order.amount, "original voucher effect");
        emit OriginalVoucherPaid(batchId, order.key, order.recipient, order.amount, fast);
    }
}
