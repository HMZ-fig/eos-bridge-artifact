/-
  BridgeCore/T3CoordinationBounds.lean
  Theorem Group T3: Post-Recovery Late-Use & Standard-Path Coordination Witnesses & Guard Soundness.
    (1) Dropping a shared atomic source-side one-shot commitment guard between the
        late-old-proof entry and the standard-ACK entry admits double-mint (2 * m > m);
        adding the shared one-shot guard guarantees totalMinted ≤ m for ALL finite executions
        while keeping BOTH entries individually reachable from init;
    (2) Authorizing early settlement from a downstream failure proof that does NOT entail
        downstream forward extinguishment (claim = 0) admits double-spend (2 * m > m).
-/
import BridgeCore.Budget
import BridgeCore.Obligation

namespace BridgeCore

namespace T3

/-! ### Part A: Shared Source-Side Atomic One-Shot Guard -/

inductive SourceEntryEv where
  | invokeLateOldProof
  | invokeStandardAck
  deriving DecidableEq, Repr

structure UnsharedGuardState where
  lateUsed : Bool
  stdUsed : Bool
  totalMinted : Nat
  deriving DecidableEq, Repr

def unsharedSystem (m : Nat) : TransitionSystem UnsharedGuardState SourceEntryEv where
  init := ⟨false, false, 0⟩
  step s e s' :=
    match e with
    | SourceEntryEv.invokeLateOldProof =>
        s.lateUsed = false ∧ s' = ⟨true, s.stdUsed, s.totalMinted + m⟩
    | SourceEntryEv.invokeStandardAck =>
        s.stdUsed = false ∧ s' = ⟨s.lateUsed, true, s.totalMinted + m⟩

/-- Concrete Type-level execution prefix (`RealExec`) executing BOTH entries without a shared guard. -/
def unshared_double_mint_exec (m : Nat) :
    RealExec (unsharedSystem m) ⟨false, false, 0⟩
      [SourceEntryEv.invokeLateOldProof, SourceEntryEv.invokeStandardAck]
      ⟨true, true, 0 + m + m⟩ :=
  RealExec.snoc SourceEntryEv.invokeStandardAck
    (RealExec.snoc SourceEntryEv.invokeLateOldProof
      (RealExec.nil : RealExec (unsharedSystem m) ⟨false, false, 0⟩ [] ⟨false, false, 0⟩)
      ⟨rfl, rfl⟩)
    ⟨rfl, rfl⟩

/-- Theorem T3.1a (Unshared Guard Double-Mint Witness):
    Without a shared atomic one-shot guard, executing both entries mints `2 * m > m` for any `m > 0`. -/
theorem source_oneshot_guard_necessary (m : Nat) (hm : m > 0) :
    ∃ sFinal, Nonempty (RealExec (unsharedSystem m) (unsharedSystem m).init
      [SourceEntryEv.invokeLateOldProof, SourceEntryEv.invokeStandardAck] sFinal) ∧
      sFinal.totalMinted > m := by
  refine ⟨⟨true, true, 0 + m + m⟩, ⟨unshared_double_mint_exec m⟩, ?_⟩
  dsimp only
  omega

/-- Source state WITH a shared atomic one-shot guard (`pConsumed : Bool`). -/
structure SharedGuardState where
  pConsumed : Bool
  totalMinted : Nat
  deriving DecidableEq, Repr

def sharedSystem (m : Nat) : TransitionSystem SharedGuardState SourceEntryEv where
  init := ⟨false, 0⟩
  step s e s' :=
    match e with
    | SourceEntryEv.invokeLateOldProof =>
        s.pConsumed = false ∧ s' = ⟨true, s.totalMinted + m⟩
    | SourceEntryEv.invokeStandardAck =>
        s.pConsumed = false ∧ s' = ⟨true, s.totalMinted + m⟩

def SharedGuardState.inv (m : Nat) (s : SharedGuardState) : Prop :=
  if s.pConsumed then s.totalMinted = m else s.totalMinted = 0

/-- Theorem T3.1b (Shared One-Shot Guard Soundness Across ALL Finite Executions):
    With a shared atomic one-shot guard, `totalMinted ≤ m` for every reachable finite execution. -/
theorem shared_oneshot_guard_sound {m : Nat} {es : List SourceEntryEv} {s : SharedGuardState}
    (exec : RealExec (sharedSystem m) (sharedSystem m).init es s) :
    s.totalMinted ≤ m := by
  suffices h : s.inv m by
    unfold SharedGuardState.inv at h
    cases hc : s.pConsumed <;> simp [hc] at h <;> omega
  induction exec with
  | nil => simp [sharedSystem, SharedGuardState.inv]
  | snoc e _ tr ih =>
      cases e with
      | invokeLateOldProof =>
          rcases tr with ⟨hNot, rfl⟩
          simp [SharedGuardState.inv, hNot] at ih ⊢
          exact ih
      | invokeStandardAck =>
          rcases tr with ⟨hNot, rfl⟩
          simp [SharedGuardState.inv, hNot] at ih ⊢
          exact ih

/-- Both entries remain individually reachable from `init` under the shared one-shot guard
    (no menu deletion). -/
def shared_late_reachable (m : Nat) :
    RealExec (sharedSystem m) (sharedSystem m).init [SourceEntryEv.invokeLateOldProof] ⟨true, 0 + m⟩ :=
  RealExec.snoc SourceEntryEv.invokeLateOldProof
    (RealExec.nil : RealExec (sharedSystem m) (sharedSystem m).init [] (sharedSystem m).init)
    ⟨rfl, rfl⟩

def shared_std_reachable (m : Nat) :
    RealExec (sharedSystem m) (sharedSystem m).init [SourceEntryEv.invokeStandardAck] ⟨true, 0 + m⟩ :=
  RealExec.snoc SourceEntryEv.invokeStandardAck
    (RealExec.nil : RealExec (sharedSystem m) (sharedSystem m).init [] (sharedSystem m).init)
    ⟨rfl, rfl⟩

/-! ### Part B: Downstream Forward Extinguishment (`claim = 0`) Double-Spend Witness -/

inductive DownstreamEv where
  | emitWeakErrorProof
  | sourceEarlyRefund
  | downstreamAsyncFulfill
  deriving DecidableEq, Repr

structure WeakProofState where
  weakProofEmitted : Bool
  downstreamResidualAlive : Bool
  sourceRefunded : Nat
  downstreamPaid : Nat
  deriving DecidableEq, Repr

def weakProofSystem (m : Nat) : TransitionSystem WeakProofState DownstreamEv where
  init := ⟨false, true, 0, 0⟩
  step s e s' :=
    match e with
    | DownstreamEv.emitWeakErrorProof =>
        s' = { s with weakProofEmitted := true }
    | DownstreamEv.sourceEarlyRefund =>
        s.weakProofEmitted = true ∧ s.sourceRefunded = 0 ∧
        s' = { s with sourceRefunded := m }
    | DownstreamEv.downstreamAsyncFulfill =>
        s.downstreamResidualAlive = true ∧ s.downstreamPaid = 0 ∧
        s' = { s with downstreamResidualAlive := false, downstreamPaid := m }

def weak_proof_double_spend_exec (m : Nat) :
    RealExec (weakProofSystem m) ⟨false, true, 0, 0⟩
      [DownstreamEv.emitWeakErrorProof, DownstreamEv.sourceEarlyRefund,
       DownstreamEv.downstreamAsyncFulfill]
      ⟨true, false, m, m⟩ :=
  RealExec.snoc DownstreamEv.downstreamAsyncFulfill
    (RealExec.snoc DownstreamEv.sourceEarlyRefund
      (RealExec.snoc DownstreamEv.emitWeakErrorProof
        (RealExec.nil : RealExec (weakProofSystem m) ⟨false, true, 0, 0⟩ [] ⟨false, true, 0, 0⟩)
        rfl)
      ⟨rfl, rfl, rfl⟩)
    ⟨rfl, rfl, rfl⟩

/-- Theorem T3.2 (Downstream Forward Extinguishment Double-Spend Witness):
    Without downstream forward extinguishment (`downstreamResidualAlive = false`),
    a valid Type-level execution pays `m` on source AND `m` on downstream (`2 * m > m`). -/
theorem downstream_forward_extinguishment_necessary (m : Nat) (hm : m > 0) :
    ∃ sFinal, Nonempty (RealExec (weakProofSystem m) (weakProofSystem m).init
      [DownstreamEv.emitWeakErrorProof, DownstreamEv.sourceEarlyRefund,
       DownstreamEv.downstreamAsyncFulfill] sFinal) ∧
      sFinal.sourceRefunded + sFinal.downstreamPaid > m := by
  refine ⟨⟨true, false, m, m⟩, ⟨weak_proof_double_spend_exec m⟩, ?_⟩
  dsimp only
  omega

end T3

end BridgeCore
