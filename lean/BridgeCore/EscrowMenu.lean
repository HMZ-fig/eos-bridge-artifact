/-
  BridgeCore/EscrowMenu.lean
  Layer 3: Shared Escrow Pool Accounting (CC-01, CC-02, CC-10) & Native Menu Preservation.
-/
import BridgeCore.Budget
import BridgeCore.Obligation

namespace BridgeCore

/-- Shared escrow pool holding own-order share `qPool`, general/other-claims pool `rPool`,
    and independent external LP protection capital `protPool`.
    Explicitly separates bank balances from module ledger totals (CC-01 / CC-02 / CC-10). -/
structure SharedPool where
  rPool : Nat        -- Pool backing other users' claims L (and replacement funds after q -> r)
  qPool : Nat        -- Outgoing in-flight escrow for own order m
  protLocked : Nat   -- Independent external LP protection capital locked for this obligation
  lpWallet : Nat     -- Independent LP wallet balance
  totalEscrow : Nat  -- Module accounting total tracked atomically with rPool + qPool (CC-01)
  deriving DecidableEq, Repr

/-- Module accounting invariant (CC-01/CC-02): totalEscrow tracks rPool + qPool exactly. -/
def SharedPool.accountingSynced (p : SharedPool) : Prop :=
  p.totalEscrow = p.rPool + p.qPool

/-- Solvency of other users' claims `L` plus any outstanding own-claim obligation `ownDue`. -/
def SharedPool.coversClaims (p : SharedPool) (otherClaims ownDue : Nat) : Prop :=
  otherClaims + ownDue ≤ p.rPool + p.protLocked

/-- Explicit Native Menu Preservation contract:
    Forbids "cheating" safety or lower bounds by disabling legitimate native bridge operations. -/
structure NativeMenuSpec (State : Type) where
  normalSuccessEnabled : State → Prop     -- Honest end-to-end fulfillment remains reachable
  standardRecoveryEnabled : State → Prop  -- Native ACK/timeout recovery remains reachable
  otherClaimsRedeemable : State → Prop    -- Unrelated users' L claims remain redeemable in any order
  legitimateRenewalEnabled : State → Prop -- Protocol-native renewal/retry paths not artificially erased

/-- A state transition system preserves ALL FOUR clauses of the native menu on valid states `Inv`. -/
def PreservesMenu {State : Type} (Inv : State → Prop) (menu : NativeMenuSpec State) : Prop :=
  ∀ s, Inv s →
    menu.normalSuccessEnabled s ∧
    menu.standardRecoveryEnabled s ∧
    menu.otherClaimsRedeemable s ∧
    menu.legitimateRenewalEnabled s

/-- Two-order redemption check on pool balance `bal` for own share `m` and other share `L` (E-36). -/
def BothRedemptionOrdersSafe (bal ownShare otherShare : Nat) : Prop :=
  (ownShare ≤ bal ∧ otherShare ≤ bal - ownShare) ∧
  (otherShare ≤ bal ∧ ownShare ≤ bal - otherShare)

theorem bothRedemptionOrdersSafe_iff (bal m L : Nat) :
    BothRedemptionOrdersSafe bal m L ↔ L + m ≤ bal := by
  unfold BothRedemptionOrdersSafe
  omega

end BridgeCore
