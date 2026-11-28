/-
  BridgeCore/UniversalBounds.lean
  Universal Protocol-Class Design Theorems (U1-U4):
    Upgrades concrete witnesses into universal theorems over arbitrary asynchronous
    bridge protocol classes, proving WHY a broadly compatible, high-performance,
    non-blocking cross-chain bridge MUST adopt the four EOS-Bridge design axioms:
      (U1) Universal Evidence-Indistinguishability Impossibility over any LocalReleaseProtocol;
      (U2) Universal Capital & No-Early-Reclaim Lower Bound over any AsyncSharedEscrowProtocol;
      (U3) Universal Dual-Entry Mutual-Exclusion Necessity over any Two-Speed Settlement Contract;
      (U4) EOS-Bridge Instantiation Tightness: `eosBridgeAsProtocol` instantiates
           `AsyncSharedEscrowProtocol` at the exact universal lower bound `kProt = m`
           and satisfies `t4_all_suffix_safety` across all reachable finite histories.
-/
import BridgeCore.Budget
import BridgeCore.Evidence
import BridgeCore.Obligation
import BridgeCore.EscrowMenu
import BridgeCore.T4MatchingConstruction

namespace BridgeCore

namespace Universal

/-! ### U1: Universal Evidence-Indistinguishability Impossibility over Arbitrary Protocols -/

/-- Any protocol specification over a transition system `(sys)` and local observer `(obs)`
    that decides whether to release/refund an obligation based solely on local observation. -/
structure LocalReleaseProtocol (State Event Obs : Type) where
  sys : TransitionSystem State Event
  obs : Observer Event Obs
  shouldRelease : Obs → Bool
  releaseUnsafeAt : State → Prop       -- Releasing at this state breaks safety (double-spend/control)
  menuRequiresReleaseAt : State → Prop -- Preserving recovery menu requires releasing at this state

def LocalReleaseProtocol.isSafe {State Event Obs : Type}
    (P : LocalReleaseProtocol State Event Obs) : Prop :=
  ∀ {es : List Event} {s : State},
    Nonempty (RealExec P.sys P.sys.init es s) →
    P.releaseUnsafeAt s →
    P.shouldRelease (P.obs.project ⟨es⟩) = false

def LocalReleaseProtocol.isMenuLive {State Event Obs : Type}
    (P : LocalReleaseProtocol State Event Obs) : Prop :=
  ∀ {es : List Event} {s : State},
    Nonempty (RealExec P.sys P.sys.init es s) →
    P.menuRequiresReleaseAt s →
    P.shouldRelease (P.obs.project ⟨es⟩) = true

/-- Universal Theorem U1:
    For ANY local release protocol `P` over ANY transition system and observer, if there exist
    two reachable Type-level executions `rBad` (unsafe to release) and `rGood` (menu requires
    release) with identical local observation, then NO such protocol `P` can be simultaneously
    safe and menu-preserving. -/
theorem universal_evidence_indistinguishability_impossibility
    {State Event Obs : Type} (P : LocalReleaseProtocol State Event Obs)
    {esBad esGood : List Event} {sBad sGood : State}
    (rBad : RealExec P.sys P.sys.init esBad sBad)
    (rGood : RealExec P.sys P.sys.init esGood sGood)
    (hUnsafe : P.releaseUnsafeAt sBad)
    (hLive : P.menuRequiresReleaseAt sGood)
    (hIndist : ObsIndistinguishable P.obs ⟨esBad⟩ ⟨esGood⟩)
    (hSafe : P.isSafe)
    (hMenu : P.isMenuLive) :
    False := by
  have hFalse : P.shouldRelease (P.obs.project ⟨esBad⟩) = false := hSafe ⟨rBad⟩ hUnsafe
  have hTrue : P.shouldRelease (P.obs.project ⟨esGood⟩) = true := hMenu ⟨rGood⟩ hLive
  have hEq : P.shouldRelease (P.obs.project ⟨esBad⟩) = P.shouldRelease (P.obs.project ⟨esGood⟩) :=
    deterministic_local_rule_agrees P.obs P.shouldRelease hIndist
  rw [hFalse, hTrue] at hEq
  cases hEq

/-! ### U2: Universal Multi-Hop Capital & No-Early-Reclaim Lower Bound over Arbitrary Protocols -/

/-- Abstract class of ANY asynchronous shared-escrow multi-hop bridge protocol operating on
    an order of size `m` alongside unrelated users' claims `L` in a shared escrow pool,
    WITHOUT a global writable ledger or global witness chain.
    `totalRBackingOf s` tracks `rPool + otherPaid` (total remaining + already paid out to `L`). -/
structure AsyncSharedEscrowProtocol (State : Type) (m L : Nat) where
  kProt : Nat                      -- Independent external LP protection capital locked by the protocol
  totalRBackingOf : State → Nat    -- Accessible general pool balance + already paid unrelated L
  protLockedOf : State → Nat       -- Current locked protection capital on B
  activeOf : State → Bool          -- Whether the protected order is active (LP locked, in-flight or post-fail)
  replacedOf : State → Bool        -- Whether real same-asset replacement q -> r has committed on B
  extinguishedOf : State → Bool    -- Whether old source refund cap is irreversibly extinguished (e.g. D succeeded)
  earlySettledOf : State → Bool    -- Whether A has settled m during intermediate silence
  lpWithdrawnOf : State → Nat      -- Amount of protection capital LP has withdrawn so far
  Reachable : State → Prop
  -- Physical conservation of non-replaced pool and bounded LP pool (no free money creation):
  noFreePoolBeforeReplace : ∀ s, Reachable s → replacedOf s = false → totalRBackingOf s ≤ L
  protBoundedByWithdraw : ∀ s, Reachable s → protLockedOf s ≤ kProt - lpWithdrawnOf s
  -- Silent-middle early settlement capability (reachability of a state where A settles before B replaces):
  hasSilentEarlyState : ∃ s, Reachable s ∧ replacedOf s = false ∧ earlySettledOf s = true
  -- Global solvency + other-claims menu preservation across ALL reachable active/settled states:
  solventAndMenuSafe : ∀ s, Reachable s →
    (earlySettledOf s = true ∨ (activeOf s = true ∧ extinguishedOf s = false)) →
    L + m ≤ totalRBackingOf s + protLockedOf s

/-- Universal Theorem U2.1 (Universal Capital Lower Bound `K_prot ≥ m`):
    EVERY protocol `P` in `AsyncSharedEscrowProtocol` (arbitrary internal state machine,
    arbitrary cryptography/messages, no free money creation) that supports silent-middle
    early settlement while preserving other users' `L` MUST lock external protection capital
    `P.kProt ≥ m`. -/
theorem universal_capital_lower_bound {State : Type} {m L : Nat}
    (P : AsyncSharedEscrowProtocol State m L) :
    P.kProt ≥ m := by
  rcases P.hasSilentEarlyState with ⟨s, hReach, hNotRep, hEarly⟩
  have hPool : P.totalRBackingOf s ≤ L := P.noFreePoolBeforeReplace s hReach hNotRep
  have hProt : P.protLockedOf s ≤ P.kProt - P.lpWithdrawnOf s := P.protBoundedByWithdraw s hReach
  have hSolv : L + m ≤ P.totalRBackingOf s + P.protLockedOf s := P.solventAndMenuSafe s hReach (Or.inl hEarly)
  omega

/-- Universal Theorem U2.2 (Universal No-Early-LP-Reclaim Lower Bound at Tight Capital `K_prot = m`):
    In EVERY capital-optimal protocol (`P.kProt = m`) in `AsyncSharedEscrowProtocol`, for any `m > 0`,
    NO reachable active state (whether in-flight or post-failure) before real same-asset replacement
    (`replaced = false`) and before irreversible extinguishment (`extinguished = false`) can permit
    ANY positive LP withdrawal (`lpWithdrawn > 0`). -/
theorem universal_no_early_reclaim_at_tight_capital {State : Type} {m L : Nat} (hm : m > 0)
    (P : AsyncSharedEscrowProtocol State m L) (hTight : P.kProt = m)
    {s : State} (hReach : P.Reachable s)
    (hActive : P.activeOf s = true)
    (hNotRep : P.replacedOf s = false)
    (hNotExt : P.extinguishedOf s = false) :
    P.lpWithdrawnOf s = 0 := by
  have hPool : P.totalRBackingOf s ≤ L := P.noFreePoolBeforeReplace s hReach hNotRep
  have hProt : P.protLockedOf s ≤ P.kProt - P.lpWithdrawnOf s := P.protBoundedByWithdraw s hReach
  have hSolv : L + m ≤ P.totalRBackingOf s + P.protLockedOf s :=
    P.solventAndMenuSafe s hReach (Or.inr ⟨hActive, hNotExt⟩)
  omega

/-! ### U3: Universal Two-Speed Coordination Necessity over Arbitrary Dual-Entry Contracts -/

/-- Arbitrary two-speed source settlement contract supporting BOTH a fast-path entry (e.g. early/late
    downstream proof) and a slow-path entry (e.g. native ACK / ZK batch recovery) for order `m`. -/
structure DualEntryContract (State Event : Type) (m : Nat) where
  sys : TransitionSystem State Event
  fastEv : Event
  slowEv : Event
  mintedOf : State → Nat
  fastAddsM : ∀ s s', sys.step s fastEv s' → mintedOf s' = mintedOf s + m
  slowAddsM : ∀ s s', sys.step s slowEv s' → mintedOf s' = mintedOf s + m

/-- Universal Theorem U3 (Universal Atomic Mutual-Exclusion Necessity):
    In ANY two-speed bridge contract `C`, if there exists a reachable state `s` from which
    `fastEv` can fire to `s₁` and `slowEv` STILL remains enabled from `s₁` to `s₂`,
    then there exists a concrete Type-level `RealExec` double-minting `mintedOf s₂ > m`. -/
theorem universal_dual_entry_mutex_necessary {State Event : Type} {m : Nat} (hm : m > 0)
    (C : DualEntryContract State Event m)
    {es : List Event} {s s₁ s₂ : State}
    (pref : RealExec C.sys C.sys.init es s)
    (hFast : C.sys.step s C.fastEv s₁)
    (hSlowAfterFast : C.sys.step s₁ C.slowEv s₂) :
    ∃ esBad, Nonempty (RealExec C.sys C.sys.init esBad s₂) ∧ C.mintedOf s₂ > m := by
  have execBad : RealExec C.sys C.sys.init ((es ++ [C.fastEv]) ++ [C.slowEv]) s₂ :=
    RealExec.snoc C.slowEv (RealExec.snoc C.fastEv pref hFast) hSlowAfterFast
  have h1 : C.mintedOf s₁ = C.mintedOf s + m := C.fastAddsM s s₁ hFast
  have h2 : C.mintedOf s₂ = C.mintedOf s₁ + m := C.slowAddsM s₁ s₂ hSlowAfterFast
  refine ⟨(es ++ [C.fastEv]) ++ [C.slowEv], ⟨execBad⟩, ?_⟩
  omega

/-! ### U4: EOS-Bridge Four-Axiom Architecture Tightness & Soundness -/

/-- Exact 4-Property Proof Contract required from any pluggable Verification Layer (`V-Layer`)
    adapter to achieve broad heterogeneous-chain compatibility without weakening safety:
      1. `finalityAnchored`: bound to a monotonic finalized state root (rejects pre-state/empty subtree);
      2. `key`: full 7-tuple key with pinned policy epoch & program hash (`FullKey`);
      3. `irreversibleExtinguishment`: excludes cert renewal (T1.3) & reversible gov/ISM change (T1.4);
      4. `positiveDeadline`: positive deadline guard (`CC-11`). -/
structure ProofContract (m : Nat) where
  finalityAnchored : Bool
  key : FullKey
  irreversibleExtinguishment : Bool
  positiveDeadline : PositiveDeadline
  amount : Nat
  deriving DecidableEq, Repr

/-- Admission predicate enforced by EOS-Bridge L1/L4 before any refund/release proof is accepted. -/
def ProofContract.isAdmissible {m : Nat} (pc : ProofContract m) : Prop :=
  pc.finalityAnchored = true ∧ pc.irreversibleExtinguishment = true ∧ pc.amount = m

/-- Any adapter proof lacking a monotonic finality anchor or irreversible extinguishment
    (e.g. unfinalized pre-state, CCTP bare expiry, LayerZero `nilify`, Hyperlane mutable ISM)
    is strictly rejected by `ProofContract.isAdmissible`. -/
theorem proofContract_rejects_unanchored_or_reversible {m : Nat} (pc : ProofContract m)
    (hBad : pc.finalityAnchored = false ∨ pc.irreversibleExtinguishment = false) :
    ¬ pc.isAdmissible := by
  rintro ⟨hFin, hIrr, _⟩
  cases hBad with
  | inl hF => rw [hF] at hFin; cases hFin
  | inr hI => rw [hI] at hIrr; cases hIrr

/-- Complete EOS-Bridge design (`T4.jointSystem`) instantiates `AsyncSharedEscrowProtocol`
    with exact minimal capital `kProt = m` across ALL reachable finite histories, where:
      - `activeOf s := s.lpLocked` (true throughout BOTH in-flight and post-failure states),
      - `extinguishedOf s := s.dSucceeded` (true ONLY on irreversible normal completion). -/
def eosBridgeAsProtocol (m L : Nat) : AsyncSharedEscrowProtocol T4.JointState m L where
  kProt := m
  totalRBackingOf s := s.rPool + s.otherPaid
  protLockedOf s := s.protLocked
  activeOf s := s.lpLocked
  replacedOf s := s.bReplaced
  extinguishedOf s := s.dSucceeded
  earlySettledOf s := s.pConsumed
  lpWithdrawnOf s := if s.lpWithdrawn then m else 0
  Reachable s := ∃ es, Nonempty (RealExec (T4.jointSystem m L) (T4.initState m L) es s)
  noFreePoolBeforeReplace := by
    intro s hReach hNotRep
    rcases hReach with ⟨_, ⟨exec⟩⟩
    have inv := T4.all_executions_preserve_inv exec
    have hr := inv.r_val
    have ho := inv.other_val
    simp [hNotRep] at hr
    cases hred : s.otherRedeemed <;> simp [hred] at hr ho <;> omega
  protBoundedByWithdraw := by
    intro s hReach
    rcases hReach with ⟨_, ⟨exec⟩⟩
    have inv := T4.all_executions_preserve_inv exec
    cases hl : s.lpLocked
    · have h0 := inv.lp_accounting.1 hl
      simp [h0.1, h0.2.2]
    · cases hw : s.lpWithdrawn
      · have h1 := inv.lp_accounting.2.1 ⟨hl, hw⟩
        simp [h1.1]
      · have h2 := inv.lp_accounting.2.2 hw
        simp [h2.1]
  hasSilentEarlyState := by
    let pref : RealExec (T4.jointSystem m L) (T4.initState m L)
        [T4.JointEv.lpDepositAndLock, T4.JointEv.sendAndForward,
         T4.JointEv.dFailExtinguished, T4.JointEv.aEarlyOrLateRefund]
        { (T4.initState m L) with
          lpLocked := true, forwarded := true, dFailed := true, pConsumed := true,
          rPool := L, qPool := m, totalEscrow := L + m, protLocked := m,
          lpWallet := 0, aRefunded := m } :=
      RealExec.snoc T4.JointEv.aEarlyOrLateRefund
        (RealExec.snoc T4.JointEv.dFailExtinguished
          (RealExec.snoc T4.JointEv.sendAndForward
            (RealExec.snoc T4.JointEv.lpDepositAndLock
              (RealExec.nil : RealExec (T4.jointSystem m L) (T4.initState m L) [] (T4.initState m L))
              ⟨rfl, rfl, rfl, rfl⟩)
            ⟨rfl, rfl, rfl⟩)
          ⟨rfl, rfl, rfl, rfl⟩)
        ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨_, ⟨_, ⟨pref⟩⟩, rfl, rfl⟩
  solventAndMenuSafe := by
    intro s hReach hNeed
    rcases hReach with ⟨_, ⟨exec⟩⟩
    have inv := T4.all_executions_preserve_inv exec
    have hr := inv.r_val
    have ho := inv.other_val
    have hLockAndNotSucc : s.lpLocked = true ∧ s.dSucceeded = false := by
      cases hNeed with
      | inl hCons =>
          have hFail : s.dFailed = true := inv.pConsumed_needs_fail hCons
          have hLock : s.lpLocked = true := inv.fwd_needs_lock (inv.fail_needs_fwd hFail)
          have hNotSucc : s.dSucceeded = false := by
            cases hs : s.dSucceeded
            · rfl
            · exfalso; exact inv.succ_fail_excl ⟨hs, hFail⟩
          exact ⟨hLock, hNotSucc⟩
      | inr hActNotExt => exact hActNotExt
    rcases hLockAndNotSucc with ⟨hLock, hNotSucc⟩
    cases hw : s.lpWithdrawn
    · have hLP := inv.lp_accounting.2.1 ⟨hLock, hw⟩
      rw [hLP.1]
      cases hred : s.otherRedeemed <;> cases hrep : s.bReplaced <;>
        simp [hred, hrep] at hr ho <;> omega
    · have hLP := inv.lp_accounting.2.2 hw
      rcases hLP.2.2 with hRep | hSucc
      · rw [hLP.1]
        cases hred : s.otherRedeemed <;> simp [hred, hRep] at hr ho <;> omega
      · rw [hNotSucc] at hSucc; cases hSucc

/-- Universal Theorem U4 (EOS-Bridge Tightness Against Universal Lower Bounds):
    For arbitrary `m > 0`, `L`:
      1. `eosBridgeAsProtocol m L` achieves the exact universal capital lower bound `kProt = m`;
      2. Every other protocol `P` in `AsyncSharedEscrowProtocol` needs at least `P.kProt ≥ (eosBridgeAsProtocol m L).kProt`;
      3. In EVERY reachable active state (both in-flight AND post-failure) before real replacement
         (`bReplaced = false`) and before irreversible completion (`dSucceeded = false`),
         `eosBridgeAsProtocol m L` permits `0` LP withdrawal. -/
theorem eosBridge_attains_universal_lower_bound (m L : Nat) (hm : m > 0) :
    ((eosBridgeAsProtocol m L).kProt = m) ∧
    (∀ (S : Type) (P : AsyncSharedEscrowProtocol S m L), P.kProt ≥ (eosBridgeAsProtocol m L).kProt) ∧
    (∀ s, (eosBridgeAsProtocol m L).Reachable s →
      (eosBridgeAsProtocol m L).activeOf s = true →
      (eosBridgeAsProtocol m L).replacedOf s = false →
      (eosBridgeAsProtocol m L).extinguishedOf s = false →
      (eosBridgeAsProtocol m L).lpWithdrawnOf s = 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro _ P
    exact universal_capital_lower_bound P
  · intro s hReach hActive hNotRep hNotExt
    exact universal_no_early_reclaim_at_tight_capital hm (eosBridgeAsProtocol m L) rfl hReach hActive hNotRep hNotExt

end Universal

end BridgeCore
