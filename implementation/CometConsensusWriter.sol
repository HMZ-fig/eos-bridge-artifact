// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.24;

library CometEncoding {
    function varint(uint256 value) internal pure returns (bytes memory result) {
        result = new bytes(0);
        while (value >= 128) {
            result = bytes.concat(result, bytes1(uint8(value) | 0x80));
            value >>= 7;
        }
        return bytes.concat(result, bytes1(uint8(value)));
    }

    function field(bytes1 tag, bytes memory value) internal pure returns (bytes memory) {
        return bytes.concat(tag, varint(value.length), value);
    }

    function timestamp(uint64 seconds_, uint32 nanos) internal pure returns (bytes memory) {
        require(seconds_ != 0 && seconds_ <= uint64(type(int64).max) && nanos < 1e9, "source time");
        return nanos == 0 ? bytes.concat(hex"08", varint(seconds_))
            : bytes.concat(hex"08", varint(seconds_), hex"10", varint(nanos));
    }

    function blockID(bytes32 hash, uint32 parts, bytes32 partHash) internal pure returns (bytes memory) {
        require(hash != 0 && parts != 0 && partHash != 0, "block ID");
        return bytes.concat(hex"0a20", hash, field(0x12, bytes.concat(hex"08", varint(parts), hex"1220", partHash)));
    }

    function fixed64(uint64 value) internal pure returns (bytes memory result) {
        result = new bytes(8);
        for (uint256 index; index < 8; ++index) result[index] = bytes1(uint8(value >> (index * 8)));
    }

    function merkle(bytes32[] memory leaves, uint256 start, uint256 length) internal pure returns (bytes32) {
        if (length == 1) return leaves[start];
        uint256 split = 1;
        while (split * 2 < length) split *= 2;
        return sha256(bytes.concat(hex"01", merkle(leaves, start, split), merkle(leaves, start + split, length - split)));
    }
}

/// Round-zero fixed-roster client for contiguous locally authenticated CometBFT 0.38 headers.
contract FixedRosterComet {
    struct Head { uint64 height; uint64 seconds_; uint32 nanos; bytes32 hash; uint32 parts; bytes32 partHash; }
    struct Validator { bytes32 x; bytes32 y; uint64 power; }
    struct Vote { uint32 index; uint64 seconds_; uint32 nanos; uint8 v; bytes32 r; bytes32 s; }

    bytes public chainID;
    bytes32 public immutable rosterHash;
    uint64 public immutable maxAge;
    uint64 public immutable maxDrift;
    uint256 public immutable totalPower;
    Head public head;
    bytes32 private appHash;
    address[] private signers;
    uint64[] private powers;

    event Accepted(uint64 indexed height, bytes32 indexed hash, bytes32 appHash, uint256 signedPower);

    constructor(bytes memory source, Head memory trusted, bytes32 roster, Validator[] memory vals, uint64 age, uint64 drift) {
        require(source.length != 0 && source.length <= 50 && trusted.height != 0 && vals.length >= 2, "bootstrap");
        require(age != 0 && age > drift && vals.length <= 64, "client bounds");
        CometEncoding.blockID(trusted.hash, trusted.parts, trusted.partHash);
        CometEncoding.timestamp(trusted.seconds_, trusted.nanos);
        uint256 prime = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f;
        bytes32[] memory leaves = new bytes32[](vals.length);
        bytes20 previousID;
        uint256 total;
        for (uint256 index; index < vals.length; ++index) {
            Validator memory val = vals[index];
            uint256 x = uint256(val.x);
            uint256 y = uint256(val.y);
            require(x < prime && y < prime && mulmod(y, y, prime) == addmod(mulmod(mulmod(x, x, prime), x, prime), 7, prime), "curve");
            bytes memory compressed = bytes.concat(bytes1(uint8(2 + y % 2)), val.x);
            bytes20 nativeID = ripemd160(abi.encodePacked(sha256(compressed)));
            require(val.power != 0 && (index == 0 || vals[index - 1].power > val.power
                || (vals[index - 1].power == val.power && previousID < nativeID)), "roster order");
            previousID = nativeID;
            address evmSigner = address(uint160(uint256(keccak256(abi.encodePacked(val.x, val.y)))));
            require(evmSigner != address(0), "signer");
            for (uint256 prior; prior < index; ++prior) require(signers[prior] != evmSigner, "duplicate signer");
            signers.push(evmSigner);
            powers.push(val.power);
            total += val.power;
            bytes memory publicKey = CometEncoding.field(0x12, compressed);
            bytes memory simple = bytes.concat(CometEncoding.field(0x0a, publicKey), hex"10", CometEncoding.varint(val.power));
            leaves[index] = sha256(bytes.concat(hex"00", simple));
        }
        require(CometEncoding.merkle(leaves, 0, vals.length) == roster, "roster commitment");
        chainID = source;
        head = trusted;
        rosterHash = roster;
        maxAge = age;
        maxDrift = drift;
        totalPower = total;
        require(fresh(trusted.seconds_), "checkpoint freshness");
    }

    function fresh(uint64 seconds_) private view returns (bool) {
        return uint256(seconds_) <= block.timestamp + maxDrift && block.timestamp <= uint256(seconds_) + maxAge;
    }

    function freshRoot(uint64 height) external view returns (bytes32) {
        require(head.height == height && appHash != 0 && fresh(head.seconds_), "source root unavailable");
        return appHash;
    }

    function update(Head calldata next, bytes32 stateRoot, bytes[] calldata fields, Vote[] calldata votes) external {
        Head memory prior = head;
        require(next.height == prior.height + 1 && next.height <= uint64(type(int64).max) && fresh(prior.seconds_)
            && fresh(next.seconds_), "source height or age");
        require(next.seconds_ > prior.seconds_ || (next.seconds_ == prior.seconds_ && next.nanos > prior.nanos), "source time order");
        require(fields.length == 14 && stateRoot != 0 && votes.length <= signers.length, "header shape");
        bytes32 rosterField = keccak256(bytes.concat(hex"0a20", rosterHash));
        require(keccak256(fields[1]) == keccak256(CometEncoding.field(0x0a, chainID))
            && keccak256(fields[2]) == keccak256(bytes.concat(hex"08", CometEncoding.varint(next.height)))
            && keccak256(fields[3]) == keccak256(CometEncoding.timestamp(next.seconds_, next.nanos))
            && keccak256(fields[4]) == keccak256(CometEncoding.blockID(prior.hash, prior.parts, prior.partHash))
            && keccak256(fields[7]) == rosterField && keccak256(fields[8]) == rosterField
            && keccak256(fields[10]) == keccak256(bytes.concat(hex"0a20", stateRoot)), "header binding");
        bytes32[] memory leaves = new bytes32[](14);
        for (uint256 index; index < 14; ++index) leaves[index] = sha256(bytes.concat(hex"00", fields[index]));
        require(CometEncoding.merkle(leaves, 0, 14) == next.hash, "source header hash");

        bytes memory blockField = CometEncoding.field(0x22, CometEncoding.blockID(next.hash, next.parts, next.partHash));
        bytes memory beginning = bytes.concat(hex"080211", CometEncoding.fixed64(next.height), blockField);
        bytes memory source = CometEncoding.field(0x32, chainID);
        uint256 signedPower;
        for (uint256 index; index < votes.length; ++index) {
            Vote calldata vote = votes[index];
            require(vote.index < signers.length && (index == 0 || votes[index - 1].index < vote.index), "vote order");
            require((vote.v == 27 || vote.v == 28) && uint256(vote.s) <=
                0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0, "vote format");
            bytes memory body = bytes.concat(beginning, CometEncoding.field(0x2a, CometEncoding.timestamp(vote.seconds_, vote.nanos)), source);
            bytes32 digest = sha256(bytes.concat(CometEncoding.varint(body.length), body));
            require(ecrecover(digest, vote.v, vote.r, vote.s) == signers[vote.index], "validator signature");
            signedPower += powers[vote.index];
        }
        require(3 * signedPower > 2 * totalPower, "voting power");
        head = next;
        appHash = stateRoot;
        emit Accepted(next.height, next.hash, stateRoot, signedPower);
    }
}

library SourceMembership {
    struct Inner { bytes prefix; bytes suffix; }
    struct Proof { bytes key; bytes value; bytes leaf; Inner[] iavl; Inner[] multistore; }

    // Comet's IAVL proofs have three nonnegative, signed protobuf varints.
    function metadata(bytes calldata wire, uint256 minimumHeight) private pure returns (uint256 offset) {
        for (uint256 fieldIndex; fieldIndex < 3; ++fieldIndex) {
            uint256 encoded;
            uint256 size;
            uint8 octet;
            do {
                require(offset < wire.length && size < 10, "IAVL metadata");
                octet = uint8(wire[offset++]);
                require(size != 9 || octet < 2, "IAVL metadata range");
                encoded |= uint256(octet & 0x7f) << (size++ * 7);
            } while (octet >= 128);
            require((size == 1 || octet != 0) && encoded & 1 == 0, "IAVL metadata format");
            if (fieldIndex == 0) require(encoded >> 1 >= minimumHeight, "IAVL height");
        }
    }

    function verify(bytes32 root, bytes memory store, Proof calldata proof) internal pure {
        require(proof.key.length != 0 && proof.value.length != 0 && proof.iavl.length <= 32
            && proof.multistore.length <= 16 && proof.leaf.length != 0 && proof.leaf[0] == 0x00
            && metadata(proof.leaf, 0) == proof.leaf.length, "IAVL leaf");
        bytes32 current = sha256(bytes.concat(proof.leaf, CometEncoding.varint(proof.key.length), proof.key, hex"20", sha256(proof.value)));
        for (uint256 index; index < proof.iavl.length; ++index) {
            Inner calldata op = proof.iavl[index];
            uint256 offset = metadata(op.prefix, index + 1);
            require((op.prefix.length == offset + 1 && op.prefix[offset] == 0x20
                && op.suffix.length == 33 && op.suffix[0] == 0x20)
                || (op.prefix.length == offset + 34 && op.prefix[offset] == 0x20
                && op.prefix[offset + 33] == 0x20 && op.suffix.length == 0), "IAVL branch");
            current = sha256(bytes.concat(op.prefix, current, op.suffix));
        }
        current = sha256(bytes.concat(hex"00", CometEncoding.varint(store.length), store, hex"20", sha256(abi.encodePacked(current))));
        for (uint256 index; index < proof.multistore.length; ++index) {
            Inner calldata op = proof.multistore[index];
            require((op.prefix.length == 1 && op.suffix.length == 32
                || op.prefix.length == 33 && op.suffix.length == 0) && op.prefix[0] == 0x01, "multistore branch");
            current = sha256(bytes.concat(op.prefix, current, op.suffix));
        }
        require(current == root, "source membership");
    }
}

interface IConsensusPoseidon {
    function poseidon(uint256[3] calldata inputs) external pure returns (uint256);
}

interface IConsensusPairProof {
    function verifyProof(uint256[2] calldata a, uint256[2][2] calldata b, uint256[2] calldata c,
        uint256[8] calldata publicValues) external view returns (bool);
}

/// Independent funded EVM obligations, with pre-agreed source B facts for each payment.
contract ConsensusEscrow {
    struct Order {
        bytes32 ackKey;
        bytes32 ackValue;
        bytes32 allocationKey;
        bytes32 allocationValue;
        address payable holder;
        uint128 amount;
    }
    struct Witness { SourceMembership.Proof ack; SourceMembership.Proof allocation; }

    uint256 private constant FIELD = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
    FixedRosterComet public immutable source;
    IConsensusPoseidon public immutable poseidon;
    IConsensusPairProof public immutable pair;
    Order[2] public orders;
    bool[2] public spent;
    uint256 public paid;
    uint64 public certifiedHeight;
    bytes32 public certifiedRoot;

    event Payment(uint8 indexed original, bytes32 indexed allocationKey, address indexed holder, uint256 amount);

    constructor(FixedRosterComet client, Order[2] memory terms, IConsensusPoseidon poseidon_, IConsensusPairProof pair_) payable {
        require(address(client).code.length != 0 && terms[0].ackKey != terms[1].ackKey
            && terms[0].allocationKey != terms[1].allocationKey, "distinct source orders");
        require(terms[0].amount != 0 && terms[1].amount != 0 && terms[0].amount <= type(uint64).max
            && terms[1].amount <= type(uint64).max && terms[0].holder != address(0)
            && terms[1].holder != address(0) && msg.value == uint256(terms[0].amount) + terms[1].amount, "funding");
        require((address(poseidon_) == address(0) && address(pair_) == address(0))
            || (address(poseidon_).code.length != 0 && address(pair_).code.length != 0), "pair contracts");
        source = client;
        poseidon = poseidon_;
        pair = pair_;
        orders = terms;
    }

    function settleDirect(uint64 height, Witness[2] calldata witnesses) external {
        bytes32 root = source.freshRoot(height);
        verifySource(root, witnesses);
        payPair();
    }

    function certify(uint64 height, Witness[2] calldata witnesses) external {
        bytes32 root = source.freshRoot(height);
        require(certifiedHeight != height, "already certified");
        verifySource(root, witnesses);
        certifiedHeight = height;
        certifiedRoot = root;
    }

    function settleCached(uint64 height) external {
        certified(height);
        payPair();
    }

    function settleGroth(uint64 height, uint256[2] calldata a, uint256[2][2] calldata b, uint256[2] calldata c) external {
        (uint256[8] memory publicValues,) = grothStatement(height);
        require(pair.verifyProof(a, b, c, publicValues), "pair proof");
        payPair();
    }

    function grothStatement(uint64 height) public view returns (uint256[8] memory publicValues, uint256 opening) {
        require(address(pair) != address(0), "pair disabled");
        bytes32 root = certified(height);
        bytes32 scope = keccak256(abi.encode(block.chainid, address(this), address(source), height, root));
        opening = uint256(scope) % FIELD;
        uint256[2] memory leaves;
        for (uint8 index; index < 2; ++index) {
            Order storage order = orders[index];
            uint256 key = uint256(keccak256(abi.encode(scope, index, order.ackKey, order.ackValue,
                order.allocationKey, order.allocationValue))) % FIELD;
            uint256 holder = uint160(address(order.holder));
            uint256 offset = 1 + 3 * index;
            publicValues[offset] = key;
            publicValues[offset + 1] = holder;
            publicValues[offset + 2] = order.amount;
            publicValues[7] += order.amount;
            leaves[index] = poseidon.poseidon([key, holder, order.amount]);
        }
        publicValues[0] = poseidon.poseidon([leaves[0], leaves[1], opening]);
    }

    function certified(uint64 height) private view returns (bytes32 root) {
        root = source.freshRoot(height);
        require(certifiedHeight == height && certifiedRoot == root, "source facts not certified");
    }

    function verifySource(bytes32 root, Witness[2] calldata witnesses) private view {
        for (uint8 index; index < 2; ++index) {
            Order storage order = orders[index];
            Witness calldata witness = witnesses[index];
            require(!spent[index], "already paid");
            require(keccak256(witness.ack.key) == order.ackKey && keccak256(witness.ack.value) == order.ackValue
                && keccak256(witness.allocation.key) == order.allocationKey
                && keccak256(witness.allocation.value) == order.allocationValue, "order evidence");
            SourceMembership.verify(root, "ibc", witness.ack);
            SourceMembership.verify(root, "protection", witness.allocation);
        }
    }

    function payPair() private {
        require(!spent[0] && !spent[1], "already paid");
        // Both source checks precede either externally observable payment.
        spent[0] = true;
        spent[1] = true;
        for (uint8 index; index < 2; ++index) {
            Order storage order = orders[index];
            paid += order.amount;
            (bool ok,) = order.holder.call{value: order.amount}("");
            require(ok, "native payment");
            emit Payment(index, order.allocationKey, order.holder, order.amount);
        }
    }
}
