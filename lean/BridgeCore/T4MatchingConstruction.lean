/-
  BridgeCore/T4MatchingConstruction.lean
  Theorem Group T4: Tight Matching Construction Achieving T1-T3 Bounds.
    - Exact minimal protection capital K_prot = m (tight with T2.1);
    - Module escrow accounting `totalEscrow = rPool + qPool` (CC-01 / CC-02);
    - LP reclaim gated on real same-asset replacement q -> r or honest D success (T2.2);
    - Shared atomic source-side one-shot guard (T3.1);
    - Downstream forward extinguishment on D error (T3.2);
    - Explicit Type-level RealExec witnesses for ALL FOUR native & early paths:
        (1) silent-middle early refund (0 B/C commits during silence),
        (2) post-LP-withdrawal late first refund using old D proof,
        (3) standard-ACK-first rejecting subsequent late refund, and
        (4) normal success path + LP release + other-claims L redemption.
    Note on scope: `aEarlyOrLateRefund` checks `s.dFailed = true` at the abstract model layer;
    native 07-tendermint / ICS23 proof verification of old D roots is anchored separately in E-49/E-86.
-/
import BridgeCore.Budget
import BridgeCore.EscrowMenu
import BridgeCore.T2CapitalBounds

namespace BridgeCore

namespace T4

inductive JointEv where
  | lpDepositAndLock
  | sendAndForward
  | dSucceed
  | dFailExtinguished
  | cBurnAndEmitQError
  | bReplaceQtoR
  | lpWithdraw
  | aEarlyOrLateRefund
  | aStandardAckRefund
  | redeemOtherClaims
  deriving DecidableEq, Repr

structure JointState where
  lpLocked : Bool
  forwarded : Bool
  dSucceeded : Bool
  dFailed : Bool
  cBurned : Bool
  bReplaced : Bool
  lpWithdrawn : Bool
  pConsumed : Bool
  otherRedeemed : Bool
  rPool : Nat
  qPool : Nat
  totalEscrow : Nat      -- Module accounting ledger synced with rPool + qPool (CC-01 / CC-02)
  protLocked : Nat
  lpWallet : Nat
  aRefunded : Nat
  dFulfilled : Nat
  otherPaid : Nat
  deriving DecidableEq, Repr

def initState (m L : Nat) : JointState where
  lpLocked := false
  forwarded := false
  dSucceeded := false
  dFailed := false
  cBurned := false
  bReplaced := false
  lpWithdrawn := false
  pConsumed := false
  otherRedeemed := false
  rPool := L
  qPool := 0
  totalEscrow := L
  protLocked := 0
  lpWallet := m
  aRefunded := 0
  dFulfilled := 0
  otherPaid := 0

def jointSystem (m L : Nat) : TransitionSystem JointState JointEv where
  init := initState m L
  step s e s' :=
    match e with
    | JointEv.lpDepositAndLock =>
        s.lpLocked = false ∧ s.forwarded = false ∧ s.lpWallet = m ∧
        s' = { s with lpLocked := true, protLocked := m, lpWallet := 0 }
    | JointEv.sendAndForward =>
        s.lpLocked = true ∧ s.forwarded = false ∧
        s' = { s with forwarded := true, qPool := m, totalEscrow := s.rPool + m }
    | JointEv.dSucceed =>
        s.forwarded = true ∧ s.dSucceeded = false ∧ s.dFailed = false ∧
        s' = { s with dSucceeded := true, dFulfilled := m }
    | JointEv.dFailExtinguished =>
        s.forwarded = true ∧ s.dSucceeded = false ∧ s.dFailed = false ∧
        s' = { s with dFailed := true }
    | JointEv.cBurnAndEmitQError =>
        s.dFailed = true ∧ s.cBurned = false ∧
        s' = { s with cBurned := true }
    | JointEv.bReplaceQtoR =>
        s.cBurned = true ∧ s.bReplaced = false ∧ s.qPool = m ∧
        s' = { s with bReplaced := true, qPool := 0, rPool := s.rPool + m, totalEscrow := s.rPool + m }
    | JointEv.lpWithdraw =>
        s.lpLocked = true ∧ s.lpWithdrawn = false ∧
        (s.bReplaced = true ∨ s.dSucceeded = true) ∧
        s' = { s with lpWithdrawn := true, protLocked := 0, lpWallet := m }
    | JointEv.aEarlyOrLateRefund =>
        s.lpLocked = true ∧ s.dFailed = true ∧ s.pConsumed = false ∧
        s' = { s with pConsumed := true, aRefunded := m }
    | JointEv.aStandardAckRefund =>
        s.bReplaced = true ∧ s.pConsumed = false ∧
        s' = { s with pConsumed := true, aRefunded := m }
    | JointEv.redeemOtherClaims =>
        s.otherRedeemed = false ∧ L ≤ s.rPool ∧
        s' = { s with otherRedeemed := true, rPool := s.rPool - L, totalEscrow := (s.rPool - L) + s.qPool, otherPaid := L }

/-- Project `JointState` into Layer 3 `SharedPool`. -/
def JointState.toSharedPool (s : JointState) : SharedPool where
  rPool := s.rPool
  qPool := s.qPool
  protLocked := s.protLocked
  lpWallet := s.lpWallet
  totalEscrow := s.totalEscrow

/-- Explicit Budget tuple `β` satisfied by T4 for order principal `m`. -/
def t4Budget (m : Nat) : Budget where
  progId := 4101
  hasSourceOneShotAuth := true
  hasProtectionControllerAuth := true
  hasDirectDownstreamRoot := true
  hasArchiveRelay := true
  persistentStore := true
  protectionCapital := m
  hasGlobalWritableLedger := false
  hasGlobalWitnessChain := false
  preservesNativeMenu := true

structure JointInv (m L : Nat) (s : JointState) : Prop where
  fwd_needs_lock : s.forwarded = true → s.lpLocked = true
  succ_needs_fwd : s.dSucceeded = true → s.forwarded = true
  fail_needs_fwd : s.dFailed = true → s.forwarded = true
  succ_fail_excl : ¬ (s.dSucceeded = true ∧ s.dFailed = true)
  cburn_needs_fail : s.cBurned = true → s.dFailed = true
  brep_needs_cburn : s.bReplaced = true → s.cBurned = true
  lp_accounting :
    (s.lpLocked = false → s.protLocked = 0 ∧ s.lpWallet = m ∧ s.lpWithdrawn = false) ∧
    (s.lpLocked = true ∧ s.lpWithdrawn = false → s.protLocked = m ∧ s.lpWallet = 0) ∧
    (s.lpWithdrawn = true → s.protLocked = 0 ∧ s.lpWallet = m ∧ (s.bReplaced = true ∨ s.dSucceeded = true))
  q_val : s.qPool = if s.forwarded = true ∧ s.bReplaced = false then m else 0
  r_val : s.rPool = (if s.otherRedeemed then 0 else L) + (if s.bReplaced then m else 0)
  total_synced : s.toSharedPool.accountingSynced
  refund_val : s.aRefunded = if s.pConsumed then m else 0
  pConsumed_needs_fail : s.pConsumed = true → s.dFailed = true
  dFulfill_val : s.dFulfilled = if s.dSucceeded then m else 0
  other_val : s.otherPaid = if s.otherRedeemed then L else 0

theorem init_inv (m L : Nat) : JointInv m L (initState m L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [initState, JointState.toSharedPool, SharedPool.accountingSynced]

theorem step_preserves_inv {m L : Nat} {s s' : JointState} {e : JointEv}
    (inv : JointInv m L s) (tr : (jointSystem m L).step s e s') :
    JointInv m L s' := by
  cases e with
  | lpDepositAndLock =>
      rcases tr with ⟨hNotLock, _, _, rfl⟩
      have hLP0 := inv.lp_accounting.1 hNotLock
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; rfl
      · intro h; exact inv.succ_needs_fwd h
      · intro h; exact inv.fail_needs_fwd h
      · exact inv.succ_fail_excl
      · exact inv.cburn_needs_fail
      · exact inv.brep_needs_cburn
      · refine ⟨?_, ?_, ?_⟩
        · intro h; cases h
        · intro _; exact ⟨rfl, rfl⟩
        · intro h; rw [hLP0.2.2] at h; cases h
      · exact inv.q_val
      · exact inv.r_val
      · exact inv.total_synced
      · exact inv.refund_val
      · exact inv.pConsumed_needs_fail
      · exact inv.dFulfill_val
      · exact inv.other_val
  | sendAndForward =>
      rcases tr with ⟨hLock, hNotFwd, rfl⟩
      have hNotFail : s.dFailed = false := by
        cases hf : s.dFailed
        · rfl
        · have := inv.fail_needs_fwd hf; rw [hNotFwd] at this; cases this
      have hNotBurn : s.cBurned = false := by
        cases hb : s.cBurned
        · rfl
        · have := inv.cburn_needs_fail hb; rw [hNotFail] at this; cases this
      have hNotRep : s.bReplaced = false := by
        cases hr : s.bReplaced
        · rfl
        · have := inv.brep_needs_cburn hr; rw [hNotBurn] at this; cases this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact hLock
      · intro _; rfl
      · intro _; rfl
      · exact inv.succ_fail_excl
      · exact inv.cburn_needs_fail
      · exact inv.brep_needs_cburn
      · exact inv.lp_accounting
      · simp [hNotRep]
      · exact inv.r_val
      · simp [JointState.toSharedPool, SharedPool.accountingSynced]
      · exact inv.refund_val
      · exact inv.pConsumed_needs_fail
      · exact inv.dFulfill_val
      · exact inv.other_val
  | dSucceed =>
      rcases tr with ⟨hFwd, _, hNotFail, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · intro _; exact hFwd
      · exact inv.fail_needs_fwd
      · intro h; rw [hNotFail] at h; cases h.2
      · exact inv.cburn_needs_fail
      · exact inv.brep_needs_cburn
      · refine ⟨inv.lp_accounting.1, inv.lp_accounting.2.1, ?_⟩
        intro hw
        rcases inv.lp_accounting.2.2 hw with ⟨hp, hw2, _⟩
        exact ⟨hp, hw2, Or.inr rfl⟩
      · exact inv.q_val
      · exact inv.r_val
      · exact inv.total_synced
      · exact inv.refund_val
      · exact inv.pConsumed_needs_fail
      · simp
      · exact inv.other_val
  | dFailExtinguished =>
      rcases tr with ⟨hFwd, hNotSucc, _, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · exact inv.succ_needs_fwd
      · intro _; exact hFwd
      · intro h; rw [hNotSucc] at h; cases h.1
      · intro _; rfl
      · exact inv.brep_needs_cburn
      · exact inv.lp_accounting
      · exact inv.q_val
      · exact inv.r_val
      · exact inv.total_synced
      · exact inv.refund_val
      · intro _; rfl
      · exact inv.dFulfill_val
      · exact inv.other_val
  | cBurnAndEmitQError =>
      rcases tr with ⟨hFail, _, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · exact inv.succ_needs_fwd
      · exact inv.fail_needs_fwd
      · exact inv.succ_fail_excl
      · intro _; exact hFail
      · intro _; rfl
      · exact inv.lp_accounting
      · exact inv.q_val
      · exact inv.r_val
      · exact inv.total_synced
      · exact inv.refund_val
      · exact inv.pConsumed_needs_fail
      · exact inv.dFulfill_val
      · exact inv.other_val
  | bReplaceQtoR =>
      rcases tr with ⟨hBurn, hNotRep, _, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · exact inv.succ_needs_fwd
      · exact inv.fail_needs_fwd
      · exact inv.succ_fail_excl
      · exact inv.cburn_needs_fail
      · intro _; exact hBurn
      · refine ⟨inv.lp_accounting.1, inv.lp_accounting.2.1, ?_⟩
        intro hw
        rcases inv.lp_accounting.2.2 hw with ⟨hp, hw2, _⟩
        exact ⟨hp, hw2, Or.inl rfl⟩
      · simp
      · have hr := inv.r_val
        simp [hNotRep] at hr
        simp [hr]
      · simp [JointState.toSharedPool, SharedPool.accountingSynced]
      · exact inv.refund_val
      · exact inv.pConsumed_needs_fail
      · exact inv.dFulfill_val
      · exact inv.other_val
  | lpWithdraw =>
      rcases tr with ⟨hLock, _, hCond, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · exact inv.succ_needs_fwd
      · exact inv.fail_needs_fwd
      · exact inv.succ_fail_excl
      · exact inv.cburn_needs_fail
      · exact inv.brep_needs_cburn
      · refine ⟨?_, ?_, ?_⟩
        · intro h; rw [hLock] at h; cases h
        · intro h; cases h.2
        · intro _; exact ⟨rfl, rfl, hCond⟩
      · exact inv.q_val
      · exact inv.r_val
      · exact inv.total_synced
      · exact inv.refund_val
      · exact inv.pConsumed_needs_fail
      · exact inv.dFulfill_val
      · exact inv.other_val
  | aEarlyOrLateRefund =>
      rcases tr with ⟨_, hFail, _, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · exact inv.succ_needs_fwd
      · exact inv.fail_needs_fwd
      · exact inv.succ_fail_excl
      · exact inv.cburn_needs_fail
      · exact inv.brep_needs_cburn
      · exact inv.lp_accounting
      · exact inv.q_val
      · exact inv.r_val
      · exact inv.total_synced
      · simp
      · intro _; exact hFail
      · exact inv.dFulfill_val
      · exact inv.other_val
  | aStandardAckRefund =>
      rcases tr with ⟨hRep, _, rfl⟩
      have hFail : s.dFailed = true := inv.cburn_needs_fail (inv.brep_needs_cburn hRep)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · exact inv.succ_needs_fwd
      · exact inv.fail_needs_fwd
      · exact inv.succ_fail_excl
      · exact inv.cburn_needs_fail
      · exact inv.brep_needs_cburn
      · exact inv.lp_accounting
      · exact inv.q_val
      · exact inv.r_val
      · exact inv.total_synced
      · simp
      · intro _; exact hFail
      · exact inv.dFulfill_val
      · exact inv.other_val
  | redeemOtherClaims =>
      rcases tr with ⟨hNotRed, _, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv.fwd_needs_lock
      · exact inv.succ_needs_fwd
      · exact inv.fail_needs_fwd
      · exact inv.succ_fail_excl
      · exact inv.cburn_needs_fail
      · exact inv.brep_needs_cburn
      · exact inv.lp_accounting
      · exact inv.q_val
      · have hr := inv.r_val
        simp [hNotRed] at hr
        simp [hr]
      · simp [JointState.toSharedPool, SharedPool.accountingSynced]
      · exact inv.refund_val
      · exact inv.pConsumed_needs_fail
      · exact inv.dFulfill_val
      · simp

/-- Master induction: ALL finite Type-level executions from `initState m L` preserve `JointInv`. -/
theorem all_executions_preserve_inv {m L : Nat} {es : List JointEv} {s : JointState}
    (exec : RealExec (jointSystem m L) (initState m L) es s) :
    JointInv m L s := by
  induction exec with
  | nil => exact init_inv m L
  | snoc _ _ tr ih => exact step_preserves_inv ih tr

/-- Theorem T4.1 (All-Suffix Safety, Solvency, Exclusivity, Accounting & Conservation):
    For arbitrary `m`, `L`, and ANY reachable Type-level execution:
      1. One-shot & mutual exclusion: `aRefunded + dFulfilled ≤ m`;
      2. Other-claims solvency: whenever `otherRedeemed = false`, `L ≤ rPool`;
      3. Backing coverage on failure branch (even AFTER LP withdraws!):
         `dFailed = true → (if otherRedeemed then 0 else L) + m ≤ rPool + protLocked`;
      4. LP capital conservation: `protLocked + lpWallet = m`;
      5. Module escrow accounting sync (`CC-01/02`): `totalEscrow = rPool + qPool`. -/
theorem t4_all_suffix_safety {m L : Nat} {es : List JointEv} {s : JointState}
    (exec : RealExec (jointSystem m L) (initState m L) es s) :
    (s.aRefunded + s.dFulfilled ≤ m) ∧
    (s.otherRedeemed = false → L ≤ s.rPool) ∧
    (s.dFailed = true → (if s.otherRedeemed then 0 else L) + m ≤ s.rPool + s.protLocked) ∧
    (s.protLocked + s.lpWallet = m) ∧
    (s.toSharedPool.accountingSynced) := by
  have inv := all_executions_preserve_inv exec
  refine ⟨?_, ?_, ?_, ?_, inv.total_synced⟩
  · have hr := inv.refund_val
    have hd := inv.dFulfill_val
    cases hp : s.pConsumed <;> cases hs : s.dSucceeded
    · simp [hp] at hr; simp [hs] at hd; omega
    · simp [hp] at hr; simp [hs] at hd; omega
    · simp [hp] at hr; simp [hs] at hd; omega
    · exfalso; exact inv.succ_fail_excl ⟨hs, inv.pConsumed_needs_fail hp⟩
  · intro hNotRed
    have hr := inv.r_val
    simp [hNotRed] at hr
    omega
  · intro hFail
    have hLock : s.lpLocked = true := inv.fwd_needs_lock (inv.fail_needs_fwd hFail)
    have hr := inv.r_val
    cases hw : s.lpWithdrawn
    · have hLP := inv.lp_accounting.2.1 ⟨hLock, hw⟩
      rw [hLP.1, hr]
      cases s.bReplaced <;> simp <;> omega
    · have hLP := inv.lp_accounting.2.2 hw
      rcases hLP.2.2 with hRep | hSucc
      · rw [hLP.1, hr, hRep]
        simp
      · exfalso; exact inv.succ_fail_excl ⟨hSucc, hFail⟩
  · cases hl : s.lpLocked
    · have h0 := inv.lp_accounting.1 hl; omega
    · cases hw : s.lpWithdrawn
      · have h1 := inv.lp_accounting.2.1 ⟨hl, hw⟩; omega
      · have h2 := inv.lp_accounting.2.2 hw; omega

/-- Witness 1: Silent-Middle Early Settlement with ZERO B/C commits during silence. -/
def silent_middle_early_exec (m L : Nat) :
    RealExec (jointSystem m L) (initState m L)
      [JointEv.lpDepositAndLock, JointEv.sendAndForward, JointEv.dFailExtinguished,
       JointEv.aEarlyOrLateRefund, JointEv.redeemOtherClaims]
      { (initState m L) with
        lpLocked := true, forwarded := true, dFailed := true, pConsumed := true,
        otherRedeemed := true, rPool := 0, qPool := m, totalEscrow := m,
        protLocked := m, lpWallet := 0, aRefunded := m, otherPaid := L } :=
  RealExec.snoc JointEv.redeemOtherClaims
    (RealExec.snoc JointEv.aEarlyOrLateRefund
      (RealExec.snoc JointEv.dFailExtinguished
        (RealExec.snoc JointEv.sendAndForward
          (RealExec.snoc JointEv.lpDepositAndLock
            (RealExec.nil : RealExec (jointSystem m L) (initState m L) [] (initState m L))
            ⟨rfl, rfl, rfl, rfl⟩)
          ⟨rfl, rfl, rfl⟩)
        ⟨rfl, rfl, rfl, rfl⟩)
      ⟨rfl, rfl, rfl, rfl⟩)
    ⟨rfl, Nat.le_refl L, by simp [initState]⟩

/-- Witness 2: Post-LP-Withdrawal Late First Refund Using Old D Proof. -/
def post_lp_withdrawal_late_refund_exec (m L : Nat) :
    RealExec (jointSystem m L) (initState m L)
      [JointEv.lpDepositAndLock, JointEv.sendAndForward, JointEv.dFailExtinguished,
       JointEv.cBurnAndEmitQError, JointEv.bReplaceQtoR, JointEv.lpWithdraw,
       JointEv.aEarlyOrLateRefund, JointEv.redeemOtherClaims]
      { (initState m L) with
        lpLocked := true, forwarded := true, dFailed := true, cBurned := true,
        bReplaced := true, lpWithdrawn := true, pConsumed := true, otherRedeemed := true,
        rPool := m, qPool := 0, totalEscrow := m, protLocked := 0, lpWallet := m,
        aRefunded := m, otherPaid := L } :=
  RealExec.snoc JointEv.redeemOtherClaims
    (RealExec.snoc JointEv.aEarlyOrLateRefund
      (RealExec.snoc JointEv.lpWithdraw
        (RealExec.snoc JointEv.bReplaceQtoR
          (RealExec.snoc JointEv.cBurnAndEmitQError
            (RealExec.snoc JointEv.dFailExtinguished
              (RealExec.snoc JointEv.sendAndForward
                (RealExec.snoc JointEv.lpDepositAndLock
                  (RealExec.nil : RealExec (jointSystem m L) (initState m L) [] (initState m L))
                  ⟨rfl, rfl, rfl, rfl⟩)
                ⟨rfl, rfl, rfl⟩)
              ⟨rfl, rfl, rfl, rfl⟩)
            ⟨rfl, rfl, rfl⟩)
          ⟨rfl, rfl, rfl, rfl⟩)
        ⟨rfl, rfl, Or.inl rfl, rfl⟩)
      ⟨rfl, rfl, rfl, rfl⟩)
    ⟨rfl, by simp [initState], by simp [initState]⟩

/-- Witness 3: Standard-ACK-First Succeeds and Blocks Subsequent Late Refund. -/
def standardFirstState (m L : Nat) : JointState :=
  { (initState m L) with
    lpLocked := true, forwarded := true, dFailed := true, cBurned := true,
    bReplaced := true, pConsumed := true, rPool := L + m, qPool := 0,
    totalEscrow := L + m, protLocked := m, lpWallet := 0, aRefunded := m }

def standard_first_exec (m L : Nat) :
    RealExec (jointSystem m L) (initState m L)
      [JointEv.lpDepositAndLock, JointEv.sendAndForward, JointEv.dFailExtinguished,
       JointEv.cBurnAndEmitQError, JointEv.bReplaceQtoR, JointEv.aStandardAckRefund]
      (standardFirstState m L) :=
  RealExec.snoc JointEv.aStandardAckRefund
    (RealExec.snoc JointEv.bReplaceQtoR
      (RealExec.snoc JointEv.cBurnAndEmitQError
        (RealExec.snoc JointEv.dFailExtinguished
          (RealExec.snoc JointEv.sendAndForward
            (RealExec.snoc JointEv.lpDepositAndLock
              (RealExec.nil : RealExec (jointSystem m L) (initState m L) [] (initState m L))
              ⟨rfl, rfl, rfl, rfl⟩)
            ⟨rfl, rfl, rfl⟩)
          ⟨rfl, rfl, rfl, rfl⟩)
        ⟨rfl, rfl, rfl⟩)
      ⟨rfl, rfl, rfl, rfl⟩)
    ⟨rfl, rfl, rfl⟩

theorem standard_first_blocks_late (m L : Nat) (sNext : JointState) :
    ¬ (jointSystem m L).step (standardFirstState m L) JointEv.aEarlyOrLateRefund sNext := by
  intro hStep
  rcases hStep with ⟨_, _, hNotConsumed, _⟩
  simp [standardFirstState] at hNotConsumed

/-- Witness 4: Normal Success Menu & LP Release Preserved. -/
def normal_success_menu_exec (m L : Nat) :
    RealExec (jointSystem m L) (initState m L)
      [JointEv.lpDepositAndLock, JointEv.sendAndForward, JointEv.dSucceed,
       JointEv.lpWithdraw, JointEv.redeemOtherClaims]
      { (initState m L) with
        lpLocked := true, forwarded := true, dSucceeded := true, lpWithdrawn := true,
        otherRedeemed := true, rPool := 0, qPool := m, totalEscrow := m,
        protLocked := 0, lpWallet := m, dFulfilled := m, otherPaid := L } :=
  RealExec.snoc JointEv.redeemOtherClaims
    (RealExec.snoc JointEv.lpWithdraw
      (RealExec.snoc JointEv.dSucceed
        (RealExec.snoc JointEv.sendAndForward
          (RealExec.snoc JointEv.lpDepositAndLock
            (RealExec.nil : RealExec (jointSystem m L) (initState m L) [] (initState m L))
            ⟨rfl, rfl, rfl, rfl⟩)
          ⟨rfl, rfl, rfl⟩)
        ⟨rfl, rfl, rfl, rfl⟩)
      ⟨rfl, rfl, Or.inr rfl, rfl⟩)
    ⟨rfl, Nat.le_refl L, by simp [initState]⟩

end T4

end BridgeCore
