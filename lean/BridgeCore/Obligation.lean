/-
  BridgeCore/Obligation.lean
  Layer 2: Two orthogonal obligation specializations sharing Layer 1 & Budget β:
    (Q) Quantity-Escrow Obligation (Hyperbridge, IBC+PFM, CCTP, intent bridges)
    (X) Exclusive-Control Obligation (ICS-721, multi-chain unique title / eBL)
-/
import BridgeCore.Budget
import BridgeCore.Evidence

namespace BridgeCore

/-- (Q) Quantity-Escrow Obligation state on the source domain.
    E: total escrowed principal; A: obligations already accounted on source; R: cumulative refunded. -/
structure QuantityObligation where
  key : FullKey
  escrow : Nat
  accounted : Nat
  refunded : Nat
  deriving DecidableEq, Repr

/-- Exact safety predicate for a cumulative release R against a realized future residual obligation `c`. -/
def QuantityObligation.safeAgainst (q : QuantityObligation) (futureResidual : Nat) : Prop :=
  q.accounted + q.refunded + futureResidual ≤ q.escrow

/-- Exact safety across a finite observed support list `S` of compatible future residuals. -/
def QuantityObligation.safeForSupport (q : QuantityObligation) (support : List Nat) : Prop :=
  ∀ c ∈ support, q.safeAgainst c

/-- Maximum element of a list of natural numbers (0 if empty). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem mem_le_listMax {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ listMax xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
      simp only [listMax]
      cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ htl => exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem listMax_mem_of_nonempty {xs : List Nat} (hne : xs ≠ []) : listMax xs ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
      cases tl with
      | nil => simp [listMax]
      | cons hd2 tl2 =>
          change max hd (listMax (hd2 :: tl2)) ∈ hd :: hd2 :: tl2
          by_cases hle : hd ≤ listMax (hd2 :: tl2)
          · rw [Nat.max_eq_right hle]
            exact List.mem_cons_of_mem hd (ih (by simp))
          · have hgt : listMax (hd2 :: tl2) ≤ hd := Nat.le_of_lt (Nat.lt_of_not_ge hle)
            rw [Nat.max_eq_left hgt]
            exact List.mem_cons_self

/-- Core exactness lemma (Q): for any non-empty support S, safety for all c ∈ S
    is equivalent to A + R + listMax S ≤ E. -/
theorem QuantityObligation.safeForSupport_iff (q : QuantityObligation)
    {support : List Nat} (hne : support ≠ []) :
    q.safeForSupport support ↔ q.accounted + q.refunded + listMax support ≤ q.escrow := by
  constructor
  · intro h
    exact h (listMax support) (listMax_mem_of_nonempty hne)
  · intro h c hc
    have hle : c ≤ listMax support := mem_le_listMax hc
    unfold QuantityObligation.safeAgainst
    omega

/-- Discrete cumulative-ratio rounding (captures E-06 discrete gap vs continuous relaxation). -/
def discretePayout (num den fillAmount : Nat) : Nat :=
  (fillAmount * num) / den

/-- (X) Exclusive-Control Obligation across an arbitrary chain set `Chain`. -/
structure ExclusiveObligation (Chain : Type) [DecidableEq Chain] where
  recordId : Nat
  activeHolder : Chain → Option Nat  -- Some holderId if chain currently recognizes active control
  attempt : Nat
  pruneWatermark : Chain → Nat       -- Monotonic pruning watermark per destination chain (E-10)

/-- Exclusive control safety: at most ONE chain recognizes any active holder (even distinct holders!). -/
def ExclusiveObligation.exclusive {Chain : Type} [DecidableEq Chain]
    (x : ExclusiveObligation Chain) : Prop :=
  ∀ c₁ c₂ h₁ h₂, x.activeHolder c₁ = some h₁ → x.activeHolder c₂ = some h₂ → c₁ = c₂ ∧ h₁ = h₂

theorem ExclusiveObligation.single_holder_exclusive {Chain : Type} [DecidableEq Chain]
    (id : Nat) (ownerChain : Chain) (holder : Nat) (att : Nat) (wm : Chain → Nat) :
    ExclusiveObligation.exclusive
      { recordId := id
        activeHolder := fun c => if c = ownerChain then some holder else none
        attempt := att
        pruneWatermark := wm } := by
  intro c₁ c₂ h₁ h₂ hc₁ hc₂
  by_cases e₁ : c₁ = ownerChain <;> by_cases e₂ : c₂ = ownerChain
  · simp [e₁] at hc₁
    simp [e₂] at hc₂
    exact ⟨e₁.trans e₂.symm, hc₁.symm.trans hc₂⟩
  · simp [e₂] at hc₂
  · simp [e₁] at hc₁
  · simp [e₁] at hc₁

end BridgeCore
