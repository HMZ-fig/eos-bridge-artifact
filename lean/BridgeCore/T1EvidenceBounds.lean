/-
  BridgeCore/T1EvidenceBounds.lean
  Theorem Group T1:
    (1) Exact safe-release iff & attainment (including E-06 discrete rounding gap);
    (2) Five-class observation-indistinguishability witnesses showing that dropping
        any of the five evidence classes yields two concrete Type-level histories with
        identical local observation where no deterministic local rule can simultaneously
        be safe on the bad history and live on the good history.
-/
import BridgeCore.Budget
import BridgeCore.Evidence
import BridgeCore.Obligation

namespace BridgeCore

namespace T1

/-! ### Part A: Positive Exact Safe-Release & Discrete Rounding Gap -/

/-- A family of Type-level valid histories realizing a finite residual-obligation support `S`
    under identical observation `o`. -/
structure ObservedSupportClass (Event Obs : Type) where
  obs : Observer Event Obs
  observedView : Obs
  residualOf : ActualHistory Event → Nat
  support : List Nat
  supportNonEmpty : support ≠ []
  allCompatible : List (ActualHistory Event)
  viewMatches : ∀ h ∈ allCompatible, obs.project h = observedView
  soundSupport : ∀ h ∈ allCompatible, residualOf h ∈ support
  attainable : ∀ c ∈ support, ∃ h ∈ allCompatible, residualOf h = c

/-- Theorem T1.0 (Exact Safe-Release Characterization & Tightness):
    A cumulative release `R` is safe across ALL real compatible histories in the observation class
    if and only if `A + R + max(support) ≤ E`. Moreover, releasing even `1` unit beyond that bound
    admits a concrete compatible history in `allCompatible` that breaks escrow solvency. -/
theorem exact_safe_release_iff {Event Obs : Type}
    (cls : ObservedSupportClass Event Obs) (q : QuantityObligation) :
    (∀ h ∈ cls.allCompatible, q.safeAgainst (cls.residualOf h)) ↔
      q.accounted + q.refunded + listMax cls.support ≤ q.escrow := by
  constructor
  · intro hAll
    have hMaxMem : listMax cls.support ∈ cls.support := listMax_mem_of_nonempty cls.supportNonEmpty
    rcases cls.attainable (listMax cls.support) hMaxMem with ⟨h, hMem, hRes⟩
    have hSafe := hAll h hMem
    unfold QuantityObligation.safeAgainst at hSafe
    omega
  · intro hBound h hMem
    have hInSup : cls.residualOf h ∈ cls.support := cls.soundSupport h hMem
    have hLe : cls.residualOf h ≤ listMax cls.support := mem_le_listMax hInSup
    unfold QuantityObligation.safeAgainst
    omega

/-- Tightness counterexample: releasing strictly above `E - A - max(support)` fails on a real history. -/
theorem release_above_bound_has_overrefund_witness {Event Obs : Type}
    (cls : ObservedSupportClass Event Obs) (q : QuantityObligation)
    (hOver : q.escrow < q.accounted + q.refunded + listMax cls.support) :
    ∃ h ∈ cls.allCompatible, ¬ q.safeAgainst (cls.residualOf h) := by
  rcases cls.attainable (listMax cls.support) (listMax_mem_of_nonempty cls.supportNonEmpty) with
    ⟨h, hMem, hRes⟩
  refine ⟨h, hMem, ?_⟩
  unfold QuantityObligation.safeAgainst
  omega

/-- Discrete cumulative-ratio rounding witness (lifts E-06 into BridgeCore):
    With escrow 10, fill increments in {3}, payout ratio 2/3, discrete achievable payout on 2 fills
    (total 6) is 4, leaving safe refund 6 (refund 7 unsafe), whereas continuous relaxation at budget 8
    gives payout 5 (strict gap between discrete max and linear relaxation). -/
theorem discrete_rounding_gap_strict :
    let discreteMax := discretePayout 2 3 6
    let relaxedCap8 := discretePayout 2 3 8
    let escrow := 10
    (escrow - discreteMax = 6) ∧
    (escrow - relaxedCap8 = 5) ∧
    (discreteMax < relaxedCap8) ∧
    (6 + discreteMax ≤ escrow) ∧
    (¬ (7 + discreteMax ≤ escrow)) := by
  decide

/-! ### Part B: Five-Class Observation-Indistinguishability Lower-Bound Witnesses -/

/-- Generic impossibility schema:
    If two Type-level histories `hBad` and `hGood` are indistinguishable to `obs`,
    yet releasing is unsafe on `hBad` while preserving normal recovery requires releasing on `hGood`,
    NO deterministic local rule reading only `obs` can be both safe and non-blocking. -/
theorem no_safe_and_live_local_rule {Event Obs : Type}
    (obs : Observer Event Obs)
    (hBad hGood : ActualHistory Event)
    (indist : ObsIndistinguishable obs hBad hGood)
    (rule : Obs → Bool)
    (safeOnBad : rule (obs.project hBad) = false)
    (liveOnGood : rule (obs.project hGood) = true) :
    False := by
  have hEq : rule (obs.project hBad) = rule (obs.project hGood) :=
    deterministic_local_rule_agrees obs rule indist
  rw [safeOnBad, liveOnGood] at hEq
  cases hEq

/-! #### Class 1: Local timeout / absence snapshot without terminal destination cancellation (E-02) -/

inductive TimeoutEv where
  | sourceSend (att : Nat)
  | localTimeout (att : Nat)
  | destActivate (att : Nat)
  | destCancel (att : Nat)
  deriving DecidableEq, Repr

def timeoutLocalObs : Observer TimeoutEv (List TimeoutEv) where
  project h := h.events.filter (fun e => match e with
    | TimeoutEv.sourceSend _ => true
    | TimeoutEv.localTimeout _ => true
    | _ => false)

def hTimeoutActivated : ActualHistory TimeoutEv :=
  ⟨[TimeoutEv.sourceSend 1, TimeoutEv.destActivate 1, TimeoutEv.localTimeout 1]⟩

def hTimeoutCancelled : ActualHistory TimeoutEv :=
  ⟨[TimeoutEv.sourceSend 1, TimeoutEv.destCancel 1, TimeoutEv.localTimeout 1]⟩

theorem t1_1_local_timeout_insufficient :
    ObsIndistinguishable timeoutLocalObs hTimeoutActivated hTimeoutCancelled ∧
    (TimeoutEv.destActivate 1 ∈ hTimeoutActivated.events) ∧
    (TimeoutEv.destCancel 1 ∈ hTimeoutCancelled.events) :=
  ⟨rfl, by simp [hTimeoutActivated], by simp [hTimeoutCancelled]⟩

/-! #### Class 2: Cross-channel / unordered high-sequence receipt cannot retire old packet (E-12) -/

inductive ChannelEv where
  | sendChan1 (seq : Nat)
  | sendChan2 (seq : Nat)
  | recvChan1 (seq : Nat)
  | recvChan2 (seq : Nat)
  deriving DecidableEq, Repr

def crossChanObs : Observer ChannelEv (List ChannelEv) where
  project h := h.events.filter (fun e => match e with
    | ChannelEv.recvChan1 1 => false
    | _ => true)

def hChan1Pending : ActualHistory ChannelEv :=
  ⟨[ChannelEv.sendChan1 1, ChannelEv.sendChan1 2, ChannelEv.recvChan1 2,
    ChannelEv.sendChan2 1, ChannelEv.recvChan2 1]⟩

def hChan1AlreadyRecv : ActualHistory ChannelEv :=
  ⟨[ChannelEv.sendChan1 1, ChannelEv.sendChan1 2, ChannelEv.recvChan1 2,
    ChannelEv.sendChan2 1, ChannelEv.recvChan2 1, ChannelEv.recvChan1 1]⟩

theorem t1_2_cross_channel_unordered_insufficient :
    ObsIndistinguishable crossChanObs hChan1Pending hChan1AlreadyRecv ∧
    (ChannelEv.recvChan1 1 ∉ hChan1Pending.events) ∧
    (ChannelEv.recvChan1 1 ∈ hChan1AlreadyRecv.events) :=
  ⟨rfl, by decide, by decide⟩

/-! #### Class 3: Certificate expiry ≠ obligation finality under renewable certs (CCTP V2, E-14) -/

inductive CertEv where
  | burn (nonce : Nat) (deadline : PositiveDeadline)
  | clockAdvance (t : Nat)
  | mintWithOld (nonce : Nat)
  | renewCert (nonce : Nat) (newDeadline : PositiveDeadline)
  | mintWithRenewed (nonce : Nat)
  deriving DecidableEq, Repr

structure OldCertView where
  oldExpired : Bool
  oldCertUsed : Bool
  deriving DecidableEq, Repr

/-- Computes old-cert expiry via `PositiveDeadline.isExpired` and checks whether `mintWithOld` occurred. -/
def oldCertObs (d : PositiveDeadline) : Observer CertEv OldCertView where
  project h :=
    let expired := h.events.any (fun e => match e with
      | CertEv.clockAdvance t => d.isExpired t
      | _ => false)
    let usedOld := h.events.any (fun e => match e with
      | CertEv.mintWithOld _ => true
      | _ => false)
    ⟨expired, usedOld⟩

def d10 : PositiveDeadline := ⟨10, by omega⟩
def d20 : PositiveDeadline := ⟨20, by omega⟩

def hCertExpiredNoRenew : ActualHistory CertEv :=
  ⟨[CertEv.burn 7 d10, CertEv.clockAdvance 10]⟩

def hCertExpiredThenRenewedMint : ActualHistory CertEv :=
  ⟨[CertEv.burn 7 d10, CertEv.clockAdvance 10, CertEv.renewCert 7 d20, CertEv.mintWithRenewed 7]⟩

theorem t1_3_cert_expiry_not_obligation_finality :
    ObsIndistinguishable (oldCertObs d10) hCertExpiredNoRenew hCertExpiredThenRenewedMint ∧
    (CertEv.mintWithRenewed 7 ∉ hCertExpiredNoRenew.events) ∧
    (CertEv.mintWithRenewed 7 ∈ hCertExpiredThenRenewedMint.events) :=
  ⟨rfl, by decide, by decide⟩

/-! #### Class 4: Current governance rejection ≠ irreversible extinguishment (CCIP RMN, E-18) -/

inductive GovEv where
  | approveMsg (id : Nat)
  | curseActivate
  | setConfigInPlace (ver : Nat)
  | swapInstance (ver : Nat)
  | curseLift
  | executeMsg (id : Nat)
  deriving DecidableEq, Repr

structure GovLocalView where
  currentlyBlocked : Bool
  configVer : Nat
  deriving DecidableEq, Repr

def govBlockedObs : Observer GovEv GovLocalView where
  project h :=
    let cursed := h.events.contains GovEv.curseActivate && !(h.events.contains GovEv.curseLift)
    let ver := if h.events.any (fun e => match e with
        | GovEv.setConfigInPlace 2 => true
        | GovEv.swapInstance 2 => true
        | _ => false) then 2 else 1
    ⟨cursed, ver⟩

def hGovInPlacePrefix : ActualHistory GovEv :=
  ⟨[GovEv.approveMsg 42, GovEv.setConfigInPlace 2, GovEv.curseActivate]⟩

def hGovSwappedPrefix : ActualHistory GovEv :=
  ⟨[GovEv.approveMsg 42, GovEv.swapInstance 2, GovEv.curseActivate]⟩

def govCanExecuteAfterLift (h : ActualHistory GovEv) : Bool :=
  h.events.contains (GovEv.approveMsg 42) && !(h.events.contains (GovEv.swapInstance 2))

theorem t1_4_governance_rejection_not_irreversible :
    ObsIndistinguishable govBlockedObs hGovInPlacePrefix hGovSwappedPrefix ∧
    (govCanExecuteAfterLift hGovInPlacePrefix = true) ∧
    (govCanExecuteAfterLift hGovSwappedPrefix = false) :=
  ⟨rfl, by decide, by decide⟩

/-! #### Class 5: Static 1-bit cutoff necessity AND sufficiency without old-birth evidence (E-98) -/

inductive CutoffEv where
  | initOrder (deadline : Nat)
  | setSourceClock (t : Nat)
  deriving DecidableEq, Repr

def noCutoffObs : Observer CutoffEv Nat where
  project h :=
    match h.events.head? with
    | some (CutoffEv.initOrder d) => d
    | _ => 0

/-- Augmented observer adding the single 1-bit threshold predicate `clock < deadline`. -/
def withCutoffBitObs : Observer CutoffEv (Nat × Bool) where
  project h :=
    let d := noCutoffObs.project h
    let ltBit := h.events.any (fun e => match e with
      | CutoffEv.setSourceClock t => decide (t < d)
      | _ => false)
    (d, ltBit)

def hBeforeCutoff : ActualHistory CutoffEv :=
  ⟨[CutoffEv.initOrder 10, CutoffEv.setSourceClock 9]⟩

def hAtCutoff : ActualHistory CutoffEv :=
  ⟨[CutoffEv.initOrder 10, CutoffEv.setSourceClock 10]⟩

def cutoffExitReachable (h : ActualHistory CutoffEv) : Bool :=
  h.events.any (fun e => match e with
    | CutoffEv.setSourceClock t => decide (t < 10)
    | _ => false)

/-- Lower Bound T1.5 (Necessity AND Sufficiency of the 1-bit Cutoff):
    (1) Necessity: without the 1-bit cutoff, `hBeforeCutoff` and `hAtCutoff` are indistinguishable,
        so no deterministic rule reading only `noCutoffObs` can separate them;
    (2) Sufficiency: the deterministic rule `Prod.snd` reading `withCutoffBitObs` exactly matches
        `cutoffExitReachable` on both histories. -/
theorem t1_5_cutoff_bit_necessary_and_sufficient :
    ObsIndistinguishable noCutoffObs hBeforeCutoff hAtCutoff ∧
    (cutoffExitReachable hBeforeCutoff = true) ∧
    (cutoffExitReachable hAtCutoff = false) ∧
    (∀ rule : Nat → Bool,
      rule (noCutoffObs.project hBeforeCutoff) = true →
      rule (noCutoffObs.project hAtCutoff) = false → False) ∧
    (Prod.snd (withCutoffBitObs.project hBeforeCutoff) = cutoffExitReachable hBeforeCutoff) ∧
    (Prod.snd (withCutoffBitObs.project hAtCutoff) = cutoffExitReachable hAtCutoff) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  intro rule h1 h2
  exact no_safe_and_live_local_rule noCutoffObs hAtCutoff hBeforeCutoff rfl rule h2 h1

end T1

end BridgeCore
