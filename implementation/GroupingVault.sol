// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {SourceMembership} from "./CometConsensusWriter.sol";

interface IGroupClient {
    function chainID() external view returns (bytes memory);
    function freshRoot(uint64 height) external view returns (bytes32);
}
interface IGroupVoucher {
    function balanceOf(address account) external view returns (uint256);
    function transfer(address recipient, uint256 amount) external returns (bool);
}
interface IGroupPoseidon2 { function poseidon(uint256[2] calldata x) external pure returns (uint256); }
interface IGroupPoseidon4 { function poseidon(uint256[4] calldata x) external pure returns (uint256); }
interface IGroupingGroth {
    function verifyProof(uint256[2] calldata a, uint256[2][2] calldata b,
        uint256[2] calldata c, uint256[6] calldata inputs) external view returns (bool);
}

/// A new, explicitly authorized same-recipient service. It does not change a
/// previously deployed vault or claim that source-authenticated grouping needs ZK.
contract IntegratedGroupingVault {
    uint256 public constant FIELD = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
    uint256 public constant ORIGINALS = 256;
    uint256 public constant PUBLIC_K = 16;
    uint256 public constant PER_BUCKET_ORIGINAL_COUNT = 16;
    struct Order { uint256 key; address recipient; uint64 amount; }
    struct Bucket { address recipient; uint256 nominal; uint256 originalCount; }
    struct CommittedBucket {
        address recipient;
        uint256 nominal;
        uint256 originalCount;
        uint256 prepaid;
        uint256 due;
        bool executed;
    }
    struct Batch {
        uint256 scope;
        uint256 root;
        uint256 count;
        uint256 nominal;
        uint256 paid;
        uint256 individualCount;
        uint256 groupRoot;
        uint256 settledBuckets;
        bool rawOpen;
        bool committed;
        uint8 mode;
        uint256 reserved;
    }
    IGroupClient public immutable client;
    IGroupVoucher public immutable token;
    IGroupPoseidon2 public immutable hashTwo;
    IGroupPoseidon4 public immutable hashFour;
    IGroupingGroth public immutable verifier;
    bytes32 public immutable sourceChain;
    bytes32 public immutable originAsset;
    bytes32 public immutable targetAsset;
    mapping(uint64 => Batch) public batches;
    // This is the direct individual-payment marker, not an assertion that every
    // original leaf was stored individually when its bucket was settled.
    mapping(uint256 => bool) public paid;
    mapping(uint64 => mapping(address => uint256)) public bucketPaid;
    mapping(uint64 => mapping(address => bool)) public bucketClosed;
    mapping(uint64 => mapping(address => bool)) public bucketReserved;
    mapping(uint64 => mapping(uint256 => CommittedBucket)) public committedBuckets;
    uint256 public totalPaid;
    uint256 public totalReserved;
    event IndividualPaid(uint64 indexed batchId, uint256 indexed key, address indexed recipient, uint256 amount, bool fast);
    event BucketSettled(uint64 indexed batchId, address indexed recipient, uint256 originalTotal, uint256 alreadyPaid, uint256 paidNow);
    event GroupSettled(uint64 indexed batchId, uint8 mode, uint256 rawRoot, uint256 groupRoot, uint256 nominal);
    event GroupCommitted(uint64 indexed batchId, uint8 mode, uint256 rawRoot, uint256 groupRoot, uint256 reserved);

    constructor(IGroupClient source, string memory originDenom, string memory targetDenom,
        IGroupPoseidon2 two, IGroupPoseidon4 four, IGroupingGroth actualVerifier)
    {
        require(address(source).code.length != 0 && address(two).code.length != 0
            && address(four).code.length != 0 && address(actualVerifier).code.length != 0, "group contracts");
        client = source;
        hashTwo = two;
        hashFour = four;
        verifier = actualVerifier;
        sourceChain = sha256(source.chainID());
        originAsset = sha256(bytes(originDenom));
        targetAsset = sha256(bytes(targetDenom));
        token = IGroupVoucher(voucherAddress(bytes(targetDenom)));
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

    function sourceRecord(uint64 height, bytes memory expectedKey, SourceMembership.Proof calldata proof)
        private view returns (uint256[6] memory r)
    {
        require(keccak256(proof.key) == keccak256(expectedKey), "source key");
        SourceMembership.verify(client.freshRoot(height), "protection", proof);
        require(proof.value.length == 192, "source record");
        r = abi.decode(proof.value, (uint256[6]));
    }

    function bindRaw(uint64 batchId, uint256 scope, uint256 root, uint256 nominal) private {
        Batch storage b = batches[batchId];
        require(scope == scopeFor(batchId) && root < FIELD && nominal != 0
            && nominal <= ORIGINALS * uint256(type(uint64).max) && b.paid <= nominal, "raw authority");
        if (b.rawOpen) require(b.scope == scope && b.root == root && b.nominal == nominal, "immutable raw batch");
        else {
            b.scope = scope; b.root = root; b.nominal = nominal; b.count = ORIGINALS; b.rawOpen = true;
        }
    }

    // Individual claims remain available on the authenticated original root.
    // It is a separate normal menu item, not used to inflate grouping performance.
    function openBatch(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof) external {
        uint256[6] memory r = sourceRecord(height, bytes.concat(bytes("eos/batch/v1/"), bytes8(batchId)), proof);
        require(r[2] == ORIGINALS && r[4] == block.chainid && r[5] == uint160(address(this)), "raw batch authority");
        bindRaw(batchId, r[0], r[1], r[3]);
    }

    function groupRecord(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof)
        private view returns (uint256[6] memory r)
    {
        // Source words: [scope, rawRoot, groupRoot, nominal, N, K].
        r = sourceRecord(height, bytes.concat(bytes("eos/group/v1/"), bytes8(batchId)), proof);
        require(r[0] == scopeFor(batchId) && r[1] < FIELD && r[2] < FIELD && r[3] != 0
            && r[3] <= ORIGINALS * uint256(type(uint64).max) && r[4] == ORIGINALS && r[5] == PUBLIC_K, "group authority");
    }

    function checkBuckets(uint256[6] memory r, Bucket[] calldata buckets) private view {
        require(buckets.length == PUBLIC_K, "actual K");
        uint256[] memory nodes = new uint256[](2 * PUBLIC_K);
        uint256 nominal;
        for (uint256 i; i < PUBLIC_K; ++i) {
            Bucket calldata v = buckets[i];
            require(v.recipient != address(0) && v.recipient != address(this)
                && (i == 0 || uint160(buckets[i - 1].recipient) < uint160(v.recipient))
                && v.originalCount == PER_BUCKET_ORIGINAL_COUNT && v.nominal >= PER_BUCKET_ORIGINAL_COUNT
                && v.nominal <= PER_BUCKET_ORIGINAL_COUNT * uint256(type(uint64).max), "canonical bucket");
            nominal += v.nominal;
            nodes[PUBLIC_K + i] = hashFour.poseidon([r[0], uint256(uint160(v.recipient)), v.nominal, v.originalCount]);
        }
        for (uint256 i = PUBLIC_K - 1; i != 0; --i) nodes[i] = hashTwo.poseidon([nodes[2 * i], nodes[2 * i + 1]]);
        require(nodes[1] == r[2] && nominal == r[3], "source K summary");
    }

    function commitK(uint64 batchId, uint256[6] memory r, Bucket[] calldata buckets, uint8 mode) private {
        checkBuckets(r, buckets);
        bindRaw(batchId, r[0], r[1], r[3]);
        Batch storage b = batches[batchId];
        require(!b.committed, "already committed");
        b.committed = true; b.groupRoot = r[2]; b.mode = mode;
        uint256 dueTotal;
        for (uint256 i; i < PUBLIC_K; ++i) {
            Bucket calldata v = buckets[i];
            require(!bucketClosed[batchId][v.recipient] && !bucketReserved[batchId][v.recipient], "bucket state");
            // Read the CURRENT native target cache at this exact transaction.
            // No stale target snapshot or disabling the fast menu is required.
            uint256 beforePaid = bucketPaid[batchId][v.recipient];
            require(beforePaid <= v.nominal, "bucket paid bound");
            uint256 due = v.nominal - beforePaid;
            bucketReserved[batchId][v.recipient] = true;
            committedBuckets[batchId][i] = CommittedBucket(v.recipient, v.nominal, v.originalCount, beforePaid, due, false);
            dueTotal += due;
        }
        require(token.balanceOf(address(this)) >= totalReserved + dueTotal, "reserved original voucher funding");
        b.reserved = dueTotal;
        totalReserved += dueTotal;
        emit GroupCommitted(batchId, mode, r[1], r[2], dueTotal);
    }

    function commitSourceSummary(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof,
        Bucket[] calldata buckets) external
    {
        commitK(batchId, groupRecord(height, batchId, proof), buckets, 0);
    }

    function commitDirect(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof,
        Bucket[] calldata buckets, Order[] calldata orders) external
    {
        uint256[6] memory r = groupRecord(height, batchId, proof);
        require(orders.length == ORIGINALS && buckets.length == PUBLIC_K, "actual N and K");
        uint256[] memory nodes = new uint256[](2 * ORIGINALS);
        uint256[16] memory sums;
        for (uint256 i; i < ORIGINALS; ++i) {
            Order calldata o = orders[i];
            require(o.key < FIELD && o.amount != 0 && o.recipient == buckets[i / PER_BUCKET_ORIGINAL_COUNT].recipient, "original grouped order");
            nodes[ORIGINALS + i] = leaf(r[0], o);
            sums[i / PER_BUCKET_ORIGINAL_COUNT] += o.amount;
        }
        for (uint256 i = ORIGINALS - 1; i != 0; --i) nodes[i] = hashTwo.poseidon([nodes[2 * i], nodes[2 * i + 1]]);
        require(nodes[1] == r[1], "actual original root");
        for (uint256 i; i < PUBLIC_K; ++i) require(sums[i] == buckets[i].nominal, "actual bucket sum");
        commitK(batchId, r, buckets, 1);
    }

    function commitGroth(uint64 height, uint64 batchId, SourceMembership.Proof calldata proof,
        Bucket[] calldata buckets, uint256[2] calldata a, uint256[2][2] calldata b, uint256[2] calldata c) external
    {
        uint256[6] memory r = groupRecord(height, batchId, proof);
        require(verifier.verifyProof(a, b, c, [r[1], r[0], r[2], r[3], r[4], r[5]]), "actual grouping proof");
        commitK(batchId, r, buckets, 2);
    }

    // Anyone may execute a pending bucket. The immutable committed table, not
    // caller-provided payees/amounts, determines each actual original-voucher
    // payment. Native precompile limits still apply to each transaction.
    function paySegment(uint64 batchId, uint256 first, uint256 count) external {
        require(batches[batchId].committed && count != 0 && first < PUBLIC_K && count <= PUBLIC_K - first,
            "committed segment");
        for (uint256 i = first; i < first + count; ++i) {
            CommittedBucket storage v = committedBuckets[batchId][i];
            if (v.executed) continue;
            v.executed = true;
            bucketPaid[batchId][v.recipient] = v.nominal;
            bucketClosed[batchId][v.recipient] = true;
            Batch storage b = batches[batchId];
            ++b.settledBuckets;
            b.reserved -= v.due;
            totalReserved -= v.due;
            b.paid += v.due;
            totalPaid += v.due;
            transferExact(v.recipient, v.due);
            emit BucketSettled(batchId, v.recipient, v.nominal, v.prepaid, v.due);
            if (b.settledBuckets == PUBLIC_K) {
                require(b.paid == b.nominal && b.reserved == 0, "group payment conservation");
                emit GroupSettled(batchId, b.mode, b.root, b.groupRoot, b.nominal);
            }
        }
    }

    function payFast(uint64 height, uint64 batchId, uint64 index, SourceMembership.Proof calldata proof) external {
        require(index < ORIGINALS && keccak256(proof.key) == keccak256(bytes.concat(
            bytes("eos/order/v1/"), bytes8(batchId), bytes8(index))), "original order key");
        SourceMembership.verify(client.freshRoot(height), "protection", proof);
        require(proof.value.length == 128, "original order record");
        uint256[4] memory r = abi.decode(proof.value, (uint256[4]));
        require(r[0] == scopeFor(batchId) && r[1] < FIELD && r[2] != 0 && r[2] < 1 << 160
            && r[3] != 0 && r[3] <= type(uint64).max, "original seal");
        payOrder(batchId, Order(r[1], address(uint160(r[2])), uint64(r[3])), true);
    }

    function authenticate(uint64 batchId, uint64 index, Order calldata order, uint256[] calldata siblings)
        private view
    {
        Batch storage b = batches[batchId];
        require(b.rawOpen && index < ORIGINALS && siblings.length == 8 && order.key < FIELD
            && order.amount != 0 && order.recipient != address(0) && order.recipient != address(this), "original membership shape");
        uint256 current = leaf(b.scope, order);
        uint256 p = index;
        for (uint256 i; i < 8; ++i) {
            require(siblings[i] < FIELD, "original sibling");
            current = p & 1 == 0 ? hashTwo.poseidon([current, siblings[i]]) : hashTwo.poseidon([siblings[i], current]);
            p >>= 1;
        }
        require(current == b.root, "original membership");
    }

    function claim(uint64 batchId, uint64 index, Order calldata order, uint256[] calldata siblings) external {
        authenticate(batchId, index, order, siblings);
        payOrder(batchId, order, false);
    }

    // The authenticated original leaf resolves its recipient bucket. No new
    // per-original storage writes are pretended when a K payment settles N.
    function isOrderPaid(uint64 batchId, uint64 index, Order calldata order, uint256[] calldata siblings)
        external view returns (bool)
    {
        authenticate(batchId, index, order, siblings);
        return paid[order.key] || bucketClosed[batchId][order.recipient];
    }

    function payOrder(uint64 batchId, Order memory order, bool fast) private {
        require(!paid[order.key] && !bucketClosed[batchId][order.recipient] && !bucketReserved[batchId][order.recipient]
            && order.recipient != address(this), "original payment state");
        paid[order.key] = true;
        bucketPaid[batchId][order.recipient] += order.amount;
        batches[batchId].paid += order.amount;
        ++batches[batchId].individualCount;
        totalPaid += order.amount;
        transferExact(order.recipient, order.amount);
        emit IndividualPaid(batchId, order.key, order.recipient, order.amount, fast);
    }

    function transferExact(address recipient, uint256 amount) private {
        if (amount == 0) return;
        uint256 beforeVault = token.balanceOf(address(this));
        uint256 beforeRecipient = token.balanceOf(recipient);
        require(beforeVault >= amount + totalReserved && token.transfer(recipient, amount), "original voucher funding/transfer");
        require(token.balanceOf(address(this)) == beforeVault - amount
            && token.balanceOf(recipient) == beforeRecipient + amount, "original voucher effect");
    }
}
