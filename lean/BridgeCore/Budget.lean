/-
  BridgeCore/Budget.lean
  Unified 10-dimensional Budget Tuple β, Domain/Key identity, and Type-level ActualHistory (CC-05).
-/

namespace BridgeCore

/-- Distinct ledger / execution domains (e.g., chains A, B, C, D). -/
abbrev DomainId := Nat

/-- Program / continuation hash commitment (CC-03: prevents silent hot-swap). -/
abbrev ProgramId := Nat

/-- Complete cross-chain migration / obligation key (CC-30, CC-31, CC-32).
    Binds issuer, origin domain, destination domain, asset, serial, epoch, and bound program. -/
structure FullKey where
  issuer : Nat
  origin : DomainId
  dest : DomainId
  asset : Nat
  serial : Nat
  epoch : Nat
  prog : ProgramId
  deriving DecidableEq, Repr

/-- Explicit 10-dimensional budget tuple β = (Prog, Auth, Obs, Root, Relay, Store, Capital, Schedule, Menu, TCB).
    Every theorem and prior-art comparison fixes this tuple explicitly so no primitive is hidden for free. -/
structure Budget where
  progId : ProgramId
  hasSourceOneShotAuth : Bool
  hasProtectionControllerAuth : Bool
  hasDirectDownstreamRoot : Bool
  hasArchiveRelay : Bool
  persistentStore : Bool
  protectionCapital : Nat
  hasGlobalWritableLedger : Bool
  hasGlobalWitnessChain : Bool
  preservesNativeMenu : Bool
  deriving DecidableEq, Repr

/-- Type-level event history wrapper (CC-05: actual execution prefix is data in Type, never Prop). -/
structure ActualHistory (Event : Type) where
  events : List Event
  deriving DecidableEq, Repr

namespace ActualHistory

def empty {Event : Type} : ActualHistory Event := ⟨[]⟩

def snoc {Event : Type} (h : ActualHistory Event) (e : Event) : ActualHistory Event :=
  ⟨h.events ++ [e]⟩

def append {Event : Type} (h : ActualHistory Event) (suffix : List Event) : ActualHistory Event :=
  ⟨h.events ++ suffix⟩

def length {Event : Type} (h : ActualHistory Event) : Nat :=
  h.events.length

/-- Prefix relation on Type-level histories. -/
def IsPrefix {Event : Type} (h₁ h₂ : ActualHistory Event) : Prop :=
  ∃ suffix : List Event, h₂.events = h₁.events ++ suffix

theorem isPrefix_refl {Event : Type} (h : ActualHistory Event) : IsPrefix h h :=
  ⟨[], by simp⟩

theorem isPrefix_trans {Event : Type} {h₁ h₂ h₃ : ActualHistory Event}
    (p₁₂ : IsPrefix h₁ h₂) (p₂₃ : IsPrefix h₂ h₃) : IsPrefix h₁ h₃ := by
  rcases p₁₂ with ⟨s₁, hs₁⟩
  rcases p₂₃ with ⟨s₂, hs₂⟩
  exact ⟨s₁ ++ s₂, by simp [hs₂, hs₁, List.append_assoc]⟩

theorem snoc_isPrefix {Event : Type} (h : ActualHistory Event) (e : Event) :
    IsPrefix h (h.snoc e) :=
  ⟨[e], rfl⟩

end ActualHistory

/-- Valid-history system parameterized by an explicit initial state and step relation
    over Type-level event lists. -/
structure TransitionSystem (State Event : Type) where
  init : State
  step : State → Event → State → Prop

/-- Inductive Type-level witness of a real execution prefix starting from parameter `s₀`
    (data-carrying, not Prop-erased; `s₀` is a parameter so induction preserves fixed start states). -/
inductive RealExec {State Event : Type} (sys : TransitionSystem State Event) (s₀ : State) :
    List Event → State → Type where
  | nil : RealExec sys s₀ [] s₀
  | snoc {s₁ s₂ : State} {es : List Event} (e : Event)
      (pref : RealExec sys s₀ es s₁)
      (tr : sys.step s₁ e s₂) :
      RealExec sys s₀ (es ++ [e]) s₂

namespace RealExec

def toHistory {State Event : Type} {sys : TransitionSystem State Event}
    {s₀ s₁ : State} {es : List Event} (_ : RealExec sys s₀ es s₁) : ActualHistory Event :=
  ⟨es⟩

def append {State Event : Type} {sys : TransitionSystem State Event}
    {s₀ s₁ s₂ : State} {es₁ es₂ : List Event}
    (r₁ : RealExec sys s₀ es₁ s₁) : RealExec sys s₁ es₂ s₂ → RealExec sys s₀ (es₁ ++ es₂) s₂
  | RealExec.nil => (List.append_nil es₁).symm ▸ r₁
  | RealExec.snoc e pref tr =>
      (List.append_assoc es₁ _ [e]).symm ▸ RealExec.snoc e (append r₁ pref) tr

end RealExec

end BridgeCore
