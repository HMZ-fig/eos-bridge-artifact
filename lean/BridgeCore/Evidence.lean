/-
  BridgeCore/Evidence.lean
  Layer 1: Authenticated Evidence, Positive Deadlines (CC-11), and Observation Indistinguishability.
-/
import BridgeCore.Budget

namespace BridgeCore

/-- Five distinct evidence/fact categories that must NEVER be conflated with obligation finality. -/
inductive EvidenceKind where
  | stateRootProof       -- Merkle/IAVL inclusion or non-membership against an adopted root
  | certificateState     -- Signed voucher / attestation with expiry & renewability metadata
  | transportReceipt     -- Channel-level receipt, ACK, error code, or timeout packet
  | governanceConfig     -- In-place vs new-instance risk/validator config update
  | localBalanceSnapshot -- Local escrow balance snapshot without full pending obligations
  deriving DecidableEq, Repr

/-- Explicit positive-deadline guard (CC-11: deadline = 0 is invalid/no-deadline, NEVER expired). -/
structure PositiveDeadline where
  cutoff : Nat
  pos : cutoff > 0
  deriving DecidableEq, Repr

def PositiveDeadline.isExpired (d : PositiveDeadline) (now : Nat) : Bool :=
  decide (now ≥ d.cutoff)

theorem PositiveDeadline.zero_never_positive (d : PositiveDeadline) : d.cutoff ≠ 0 :=
  Nat.ne_of_gt d.pos

/-- Certificate record distinguishing expiry from renewability (CCTP V2 semantics, E-14). -/
structure CertRecord where
  key : FullKey
  nonce : Nat
  deadline : PositiveDeadline
  consumed : Bool
  renewable : Bool
  deriving DecidableEq, Repr

/-- Governance / RMN approval state distinguishing in-place config updates from instance swap (CCIP, E-18). -/
structure GovApprovalState where
  msgKey : FullKey
  approved : Bool
  cursed : Bool
  configVersion : Nat
  inPlaceRetention : Bool
  deriving DecidableEq, Repr

/-- Abstract observation projector from a Type-level execution history to a role's readable view. -/
structure Observer (Event Obs : Type) where
  project : ActualHistory Event → Obs

/-- Two Type-level histories are observationally indistinguishable to an observer iff their projections match.
    Declared `abbrev` so `Decidable` synthesis and `rfl` reduce transparently in Lean 4.36. -/
abbrev ObsIndistinguishable {Event Obs : Type} (obs : Observer Event Obs)
    (h₁ h₂ : ActualHistory Event) : Prop :=
  obs.project h₁ = obs.project h₂

theorem obsIndist_refl {Event Obs : Type} (obs : Observer Event Obs) (h : ActualHistory Event) :
    ObsIndistinguishable obs h h := rfl

theorem obsIndist_symm {Event Obs : Type} (obs : Observer Event Obs) {h₁ h₂ : ActualHistory Event}
    (h : ObsIndistinguishable obs h₁ h₂) : ObsIndistinguishable obs h₂ h₁ := h.symm

theorem obsIndist_trans {Event Obs : Type} (obs : Observer Event Obs) {h₁ h₂ h₃ : ActualHistory Event}
    (h₁₂ : ObsIndistinguishable obs h₁ h₂) (h₂₃ : ObsIndistinguishable obs h₂ h₃) :
    ObsIndistinguishable obs h₁ h₃ := h₁₂.trans h₂₃

/-- Any deterministic local decision rule reading ONLY the observer projection `obs.project h`
    MUST return the exact same decision on two indistinguishable histories. -/
theorem deterministic_local_rule_agrees {Event Obs Decision : Type}
    (obs : Observer Event Obs) (rule : Obs → Decision)
    {h₁ h₂ : ActualHistory Event}
    (indist : ObsIndistinguishable obs h₁ h₂) :
    rule (obs.project h₁) = rule (obs.project h₂) :=
  congrArg rule indist

end BridgeCore
