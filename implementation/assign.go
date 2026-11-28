package custody

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"strconv"

	"cosmossdk.io/math"
	"crypto-craft/e85-protected-restoration/protection"
	"crypto-craft/l3-native-settlement-interface/source"
	sdk "github.com/cosmos/cosmos-sdk/types"
	transfer "github.com/cosmos/ibc-go/v8/modules/apps/transfer/types"
	channel "github.com/cosmos/ibc-go/v8/modules/core/04-channel/types"
 client "github.com/cosmos/ibc-go/v8/modules/core/02-client/types"
	host "github.com/cosmos/ibc-go/v8/modules/core/24-host"
)

type destination struct {
	Chain     uint64 `json:"chain"`
	Service   string `json:"service"`
	Writer    string `json:"writer"`
	Recipient string `json:"recipient"`
	Asset     string `json:"asset"`
	Amount    string `json:"amount"`
}

func (s service) Assign(goCtx context.Context, msg *MsgAssign) (*MsgAssignResponse, error) {
  return s.assign(goCtx, msg, false)
}
func (s service) AssignEarly(goCtx context.Context, msg *MsgAssignEarly) (*MsgAssignResponse, error) {
  return s.assign(goCtx, &MsgAssign{Signer:msg.Signer, OriginalAck:msg.OriginalAck, Transfer:msg.Transfer}, true)
}
func (s service) assign(goCtx context.Context, msg *MsgAssign, early bool) (*MsgAssignResponse, error) {
	ctx, commit := sdk.UnwrapSDKContext(goCtx).CacheContext()
	if ctx.ChainID() != s.route.Origin {
		return nil, errors.New("wrong assignment chain")
	}
	var ack channel.MsgAcknowledgement
	if err := s.codec.Unmarshal(msg.OriginalAck, &ack); err != nil {
		return nil, err
	}
	var send transfer.MsgTransfer
	if err := s.codec.Unmarshal(msg.Transfer, &send); err != nil {
		return nil, err
	}
	if err := ack.ValidateBasic(); err != nil {
		return nil, err
	}
	if err := send.ValidateBasic(); err != nil {
		return nil, err
	}
	p := ack.Packet
	if !s.matchesParent(p) || ack.Signer != msg.Signer || send.Sender != msg.Signer ||
		send.SourcePort != transfer.PortID || send.SourceChannel != s.route.SuccessorSource {
		return nil, errors.New("assignment signer or route mismatch")
	}
	var original transfer.FungibleTokenPacketData
	if err := transfer.ModuleCdc.UnmarshalJSON(p.Data, &original); err != nil {
		return nil, err
	}
	const baseAsset = "ucoin"
	path := transfer.GetPrefixedDenom(p.SourcePort, p.SourceChannel, baseAsset)
	denom := transfer.ParseDenomTrace(path).IBCDenom()
	amount, ok := math.NewIntFromString(original.Amount)
	if !ok || !amount.IsPositive() || !amount.IsUint64() || original.Sender != msg.Signer ||
		original.Denom != path || send.Token.Denom != denom || !send.Token.Amount.Equal(amount) || send.Memo != "" {
		return nil, errors.New("assignment voucher or original holder mismatch")
	}
	var envelope struct {
		Destination destination `json:"eos_destination"`
	}
	if err := json.Unmarshal([]byte(original.Memo), &envelope); err != nil {
		return nil, err
	}
	terms := envelope.Destination
	targetDenom := transfer.ParseDenomTrace(transfer.GetPrefixedDenom(transfer.PortID, s.route.SuccessorTarget, path)).IBCDenom()
	if terms.Chain != s.route.TargetEVM || terms.Service != s.route.Service || terms.Asset != s.route.TargetDenom ||
		terms.Asset != targetDenom || terms.Amount != strconv.FormatUint(amount.Uint64(), 10) {
		return nil, errors.New("assignment destination terms mismatch")
	}
	writer, err := addressWord(terms.Writer)
	if err != nil {
		return nil, err
	}
	recipient, err := addressWord(terms.Recipient)
	if err != nil || send.Receiver != sdk.AccAddress(writer[12:]).String() {
		return nil, errors.New("assignment is not to the authorized writer")
	}
	if _, _, err := s.packetConnection(ctx, p.SourcePort, p.SourceChannel, p.DestinationPort, p.DestinationChannel, s.route.Backing); err != nil {
		return nil, err
	}
	if _, _, err := s.packetConnection(ctx, send.SourcePort, send.SourceChannel, transfer.PortID, s.route.SuccessorTarget, s.route.Target); err != nil {
		return nil, err
	}
	var oldAck channel.Acknowledgement
	if err := channel.SubModuleCdc.UnmarshalJSON(ack.Acknowledgement, &oldAck); err != nil {
		return nil, err
	}
	if oldAck.ValidateBasic() != nil || oldAck.Success() {
		return nil, errors.New("assignment requires original Error ACK")
	}
	store := ctx.KVStore(s.store)
	if store.Has(PendingKey(p)) || store.Has(SealedKey(p)) ||
		!bytes.Equal(s.ibc.ChannelKeeper.GetPacketCommitment(ctx, p.SourcePort, p.SourceChannel, p.Sequence), channel.CommitPacket(s.codec, p)) {
		return nil, errors.New("original packet is not pending")
	}
	var archive source.ArchiveProof
	var originalAllocation protection.Allocation
	if err := json.Unmarshal(store.Get(source.ArchiveKey(p)), &archive); err != nil {
		return nil, err
	}
	if err := json.Unmarshal(archive.Allocation.Value, &originalAllocation); err != nil {
		return nil, err
	}
	pWire, qWire := s.codec.MustMarshal(&p), s.codec.MustMarshal(&archive.Q)
	if !bytes.Equal(pWire, s.codec.MustMarshal(&archive.P)) || !bytes.Equal(qWire, s.codec.MustMarshal(&originalAllocation.Q)) ||
		!bytes.Equal(pWire, s.codec.MustMarshal(&originalAllocation.P)) || originalAllocation.Program != protection.ProgramID || originalAllocation.AllocationEpoch == 0 ||
		originalAllocation.Amount != terms.Amount || originalAllocation.Asset != baseAsset {
		return nil, errors.New("original allocation is not bound to the assignment")
	}
	holder, err := sdk.AccAddressFromBech32(msg.Signer)
	if err != nil {
		return nil, err
	}
	escrow := transfer.GetEscrowAddress(send.SourcePort, send.SourceChannel)
	beforeHolder := s.bank.GetBalance(ctx, holder, denom).Amount
	beforeEscrow := s.bank.GetBalance(ctx, escrow, denom).Amount
	beforeSupply := s.bank.GetSupply(ctx, denom).Amount
	beforeTotal := s.transfer.GetTotalEscrowForDenom(ctx, denom).Amount
	var result *channel.MsgAcknowledgementResponse
  if early {
    if s.early == nil { return nil, errors.New("early assignment is not installed") }
    proof := source.Membership{Height:client.NewHeight(ack.ProofHeight.RevisionNumber, ack.ProofHeight.RevisionHeight),
      Value:channel.CommitAcknowledgement(ack.Acknowledgement), Proof:ack.ProofAcked}
    err = s.early.Early(ctx, p, ack.Acknowledgement, proof)
    result = &channel.MsgAcknowledgementResponse{Result:channel.SUCCESS}
  } else { result, err = s.ibc.Acknowledgement(sdk.WrapSDKContext(ctx), &ack) }
	if err != nil {
		return nil, err
	}
	if result.Result != channel.SUCCESS || len(s.ibc.ChannelKeeper.GetPacketCommitment(ctx, p.SourcePort, p.SourceChannel, p.Sequence)) != 0 ||
		!s.bank.GetBalance(ctx, holder, denom).Amount.Equal(beforeHolder.Add(amount)) || !s.bank.GetSupply(ctx, denom).Amount.Equal(beforeSupply.Add(amount)) {
		return nil, errors.New("stock refund did not restore this original voucher")
	}
	sent, err := s.transfer.Transfer(sdk.WrapSDKContext(ctx), &send)
	if err != nil {
		return nil, err
	}
	data := transfer.NewFungibleTokenPacketData(path, original.Amount, msg.Signer, send.Receiver, send.Memo)
	successor := channel.NewPacket(data.GetBytes(), sent.Sequence, send.SourcePort, send.SourceChannel,
		transfer.PortID, s.route.SuccessorTarget, send.TimeoutHeight, send.TimeoutTimestamp)
	if err := successor.ValidateBasic(); err != nil {
		return nil, err
	}
	successorCommitment := channel.CommitPacket(s.codec, successor)
	if !bytes.Equal(successorCommitment, s.ibc.ChannelKeeper.GetPacketCommitment(ctx, successor.SourcePort, successor.SourceChannel, successor.Sequence)) ||
		!s.bank.GetBalance(ctx, holder, denom).Amount.Equal(beforeHolder) || !s.bank.GetSupply(ctx, denom).Amount.Equal(beforeSupply.Add(amount)) ||
		!s.bank.GetBalance(ctx, escrow, denom).Amount.Equal(beforeEscrow.Add(amount)) ||
		!s.transfer.GetTotalEscrowForDenom(ctx, denom).Amount.Equal(beforeTotal.Add(amount)) {
		return nil, errors.New("stock transfer did not escrow this original voucher")
	}
	sWire := s.codec.MustMarshal(&successor)
	value := bytes.Join([][]byte{digest([]byte(s.route.Origin)), digest(pWire), digest(qWire), number(originalAllocation.AllocationEpoch),
		digest([]byte(denom)), number(amount.Uint64()), number(terms.Chain), digest([]byte(terms.Service)), writer, recipient,
		digest([]byte(targetDenom)), digest(sWire), successorCommitment, make([]byte, 32), digest(protection.AllocationKey(p)),
		digest(host.PacketAcknowledgementKey(p.DestinationPort, p.DestinationChannel, p.Sequence))}, nil)
	record, err := json.Marshal(pending{Value: value, Successor: successor})
	if err != nil {
		return nil, err
	}
	store.Set(PendingKey(p), record)
	commit()
	return &MsgAssignResponse{Successor: sWire}, nil
}
