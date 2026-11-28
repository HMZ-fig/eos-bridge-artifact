import Std

namespace FixedAckVerificationSchedule

-- Each row describes one distinct required ACK statement and its stock writer.
structure AckFact where
  live : Bool
  beforeAnyWriter : Bool

structure Calls where
  beforeAnyWriter : Nat
  outsideWriterLater : Nat
  inStockWriter : Nat

def Calls.total (calls : Calls) : Nat :=
  calls.beforeAnyWriter + calls.outsideWriterLater + calls.inStockWriter

-- Only the native individual verifier establishes a fresh fact. A live stock
-- writer runs it unconditionally. A consumed stock NOOP cannot establish it.
def Covers (fact : AckFact) (calls : Calls) : Prop :=
  (fact.live = true → 1 ≤ calls.inStockWriter) ∧
  (fact.live = false →
    1 ≤ calls.beforeAnyWriter + calls.outsideWriterLater ∧ calls.inStockWriter = 0) ∧
  (fact.beforeAnyWriter = true → 1 ≤ calls.beforeAnyWriter)

def AckFact.forcedRepeat (fact : AckFact) : Nat :=
  if fact.live && fact.beforeAnyWriter then 1 else 0

def minimumCalls (fact : AckFact) : Calls :=
  match fact.live, fact.beforeAnyWriter with
  | true, true => ⟨1, 0, 1⟩
  | true, false => ⟨0, 0, 1⟩
  | false, true => ⟨1, 0, 0⟩
  | false, false => ⟨0, 1, 0⟩

theorem every_cover_has_required_calls (fact : AckFact) (calls : Calls)
    (covered : Covers fact calls) : 1 + fact.forcedRepeat ≤ calls.total := by
  cases fact with
  | mk live beforeAnyWriter =>
    cases live <;> cases beforeAnyWriter <;>
      simp [Covers, AckFact.forcedRepeat, Calls.total] at covered ⊢ <;> omega

theorem minimum_calls_are_a_cover (fact : AckFact) : Covers fact (minimumCalls fact) := by
  cases fact with
  | mk live beforeAnyWriter =>
    cases live <;> cases beforeAnyWriter <;> simp [Covers, minimumCalls]

theorem minimum_calls_count (fact : AckFact) :
    (minimumCalls fact).total = 1 + fact.forcedRepeat := by
  cases fact with
  | mk live beforeAnyWriter =>
    cases live <;> cases beforeAnyWriter <;> rfl

def callCount (schedule : List (AckFact × Calls)) : Nat :=
  (schedule.map (fun row => row.2.total)).sum

def forcedRepeats (facts : List AckFact) : Nat :=
  (facts.map AckFact.forcedRepeat).sum

theorem batch_lower_bound (schedule : List (AckFact × Calls))
    (covered : ∀ row ∈ schedule, Covers row.1 row.2) :
    schedule.length + forcedRepeats (schedule.map Prod.fst) ≤ callCount schedule := by
  induction schedule with
  | nil => simp [forcedRepeats, callCount]
  | cons row rest ih =>
    have first := every_cover_has_required_calls row.1 row.2 (covered row (by simp))
    have restBound := ih (fun entry member => covered entry (by simp [member]))
    simp [forcedRepeats, callCount] at restBound ⊢
    omega

def minimumSchedule (facts : List AckFact) : List (AckFact × Calls) :=
  facts.map (fun fact => (fact, minimumCalls fact))

theorem bound_is_attained (facts : List AckFact) :
    (minimumSchedule facts).map Prod.fst = facts ∧
    (∀ row ∈ minimumSchedule facts, Covers row.1 row.2) ∧
    callCount (minimumSchedule facts) = facts.length + forcedRepeats facts := by
  induction facts with
  | nil => simp [minimumSchedule, forcedRepeats, callCount]
  | cons fact rest ih =>
    rcases ih with ⟨sameFacts, restCovered, restCount⟩
    constructor
    · simpa [minimumSchedule] using sameFacts
    constructor
    · intro row member
      simp only [minimumSchedule, List.map_cons, List.mem_cons] at member
      rcases member with same | member
      · subst row
        exact minimum_calls_are_a_cover fact
      · exact restCovered row member
    · change (minimumCalls fact).total + callCount (minimumSchedule rest) =
        rest.length + 1 + (fact.forcedRepeat + forcedRepeats rest)
      rw [minimum_calls_count, restCount]
      omega

-- No payment or store behavior is simulated here. These instances classify
-- the fresh ACK statements of the fixed two-item transaction observations.
example : callCount (minimumSchedule [⟨true, false⟩, ⟨true, false⟩]) = 2 := rfl
example : callCount (minimumSchedule [⟨false, false⟩, ⟨true, false⟩]) = 2 := rfl
example : callCount (minimumSchedule [⟨true, true⟩, ⟨true, true⟩]) = 4 := rfl
example : callCount (minimumSchedule [⟨false, true⟩, ⟨true, true⟩]) = 3 := rfl
example : callCount (minimumSchedule [⟨true, false⟩, ⟨true, true⟩, ⟨false, true⟩]) = 4 := rfl

#print axioms batch_lower_bound
#print axioms bound_is_attained

end FixedAckVerificationSchedule
