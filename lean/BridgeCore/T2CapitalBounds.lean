/-
  BridgeCore/T2CapitalBounds.lean
  Theorem Group T2: Shared-Escrow Multi-Hop Capital & Reclaim Lower Bounds.
    (1) Minimum independent protection capital K_prot ≥ m under silent-middle early settlement
        preserving other-claims L and native recovery menu;
    (2) No-early-LP-reclaim lower bound before real same-asset replacement or irreversible extinction;
    (3) Non-burn r=L redemption-order obstruction (E-36) & revisited-domain pool alias obstruction (E-59).
-/
import BridgeCore.Budget
import BridgeCore.EscrowMenu

namespace BridgeCore

namespace T2

structure MultihopEscrowConfig where
  m : Nat
  mPos : m > 0
  L : Nat
  kProt : Nat
  deriving DecidableEq, Repr

/-- State snapshot during silent-middle window (B has NOT executed q -> r replacement yet,
    so B's `rPool` still only holds `L`, while `qPool = m` is locked in-flight). -/
def silentMiddlePool (cfg : MultihopEscrowConfig) : SharedPool where
  rPool := cfg.L
  qPool := cfg.m
  protLocked := cfg.kProt
  lpWallet := 0
  totalEscrow := cfg.L + cfg.m

theorem silentMiddlePool_accountingSynced (cfg : MultihopEscrowConfig) :
    (silentMiddlePool cfg).accountingSynced := rfl

/-- Solvency of other users' claims `L` plus source A's silent-middle settled `m`. -/
def SilentEarlySettlementSolvent (cfg : MultihopEscrowConfig) : Prop :=
  (silentMiddlePool cfg).coversClaims cfg.L cfg.m

/-- Theorem T2.1 (Capital Solvency Characterization `K_prot ≥ m`):
    In the shared-escrow silent-middle state where `rPool = L` and `qPool = m` is unreplaced,
    simultaneously covering `L` and `m` without borrowing from `L` holds iff `kProt ≥ m`. -/
theorem capital_lower_bound_ge_m (cfg : MultihopEscrowConfig) :
    SilentEarlySettlementSolvent cfg ↔ cfg.kProt ≥ cfg.m := by
  unfold SilentEarlySettlementSolvent SharedPool.coversClaims silentMiddlePool
  dsimp only
  omega

theorem kProt_lt_m_violates_solvency (cfg : MultihopEscrowConfig) (hLt : cfg.kProt < cfg.m) :
    ¬ SilentEarlySettlementSolvent cfg ∧
    (silentMiddlePool cfg).rPool + (silentMiddlePool cfg).protLocked < cfg.L + cfg.m := by
  constructor
  · rw [capital_lower_bound_ge_m]
    omega
  · unfold silentMiddlePool
    dsimp only
    omega

structure PreReplacementWithdrawState where
  cfg : MultihopEscrowConfig
  replaced : Bool
  extinguished : Bool
  withdrawn : Nat
  deriving DecidableEq, Repr

def PreReplacementWithdrawState.remainingBacking (st : PreReplacementWithdrawState) : Nat :=
  let rAfter := if st.replaced then st.cfg.L + st.cfg.m else st.cfg.L
  let protAfter := st.cfg.kProt - st.withdrawn
  rAfter + protAfter

def PreReplacementWithdrawState.postWithdrawSolvent (st : PreReplacementWithdrawState) : Prop :=
  if st.extinguished then
    st.cfg.L ≤ st.remainingBacking
  else
    st.cfg.L + st.cfg.m ≤ st.remainingBacking

/-- Theorem T2.2a (No-Early-LP-Reclaim at Minimal Capital `kProt = m`):
    Before real same-asset replacement (`replaced = false`) and before irreversible extinction
    (`extinguished = false`), ANY positive LP withdrawal `w > 0` violates post-withdrawal `L + m` solvency. -/
theorem no_early_lp_reclaim_before_replacement (cfg : MultihopEscrowConfig)
    (hMin : cfg.kProt = cfg.m) (w : Nat) (hwPos : w > 0) (hwLe : w ≤ cfg.kProt) :
    ¬ ({ cfg := cfg, replaced := false, extinguished := false, withdrawn := w }
        : PreReplacementWithdrawState).postWithdrawSolvent := by
  simp only [PreReplacementWithdrawState.postWithdrawSolvent, PreReplacementWithdrawState.remainingBacking,
    Bool.false_eq_true, ↓reduceIte]
  omega

/-- Theorem T2.2b (Safe LP Reclaim After Real Same-Asset Replacement):
    After real replacement (`replaced = true`), LP can safely withdraw any `w ≤ kProt`
    (in particular full `m`) while preserving `L + m` solvency even if old cap stays exercisable. -/
theorem safe_lp_reclaim_after_replacement (cfg : MultihopEscrowConfig) (w : Nat) :
    ({ cfg := cfg, replaced := true, extinguished := false, withdrawn := w }
      : PreReplacementWithdrawState).postWithdrawSolvent := by
  simp only [PreReplacementWithdrawState.postWithdrawSolvent, PreReplacementWithdrawState.remainingBacking,
    Bool.false_eq_true, ↓reduceIte]
  omega

/-- Theorem T2.3a (Non-Burn Pool Obstruction, lifts E-36 into BridgeCore):
    On a non-burn route where B's `rPool` starts at `L` (`kProt = 0`), both redemption orders
    are impossible for `m > 0`; real restoration replacement (`rPool = L + m`) is necessary & sufficient. -/
theorem non_burn_obstruction_without_replacement (m L : Nat) (hm : m > 0) :
    ¬ BothRedemptionOrdersSafe L m L ∧ BothRedemptionOrdersSafe (L + m) m L := by
  rw [bothRedemptionOrdersSafe_iff, bothRedemptionOrdersSafe_iff]
  omega

/-- Theorem T2.3b (Revisited-Domain Physical Pool Alias Accounting Obstruction, lifts E-59):
    When two hops share one physical pool balance `m > 0`, naive double-counting `m + m`
    strictly exceeds physical backing and cannot cover two simultaneous draws of `m`. -/
theorem revisited_domain_alias_obstruction (m : Nat) (hm : m > 0) :
    let physicalPool := m
    let naiveDoubleCount := m + m
    physicalPool < naiveDoubleCount ∧ ¬ (m + m ≤ physicalPool) := by
  omega

end T2

end BridgeCore
