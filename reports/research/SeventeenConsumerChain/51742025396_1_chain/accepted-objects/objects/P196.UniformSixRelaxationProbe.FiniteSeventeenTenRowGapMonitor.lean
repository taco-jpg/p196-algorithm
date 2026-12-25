import P196.UniformSixRelaxationProbe.FiniteTenRowGapMonitor

/-! Exact seventeen-start monitoring by transport of the accepted ten-row
monitor. The token coefficient involution exchanges8 and17; every other
coefficient, inlet and phase is unchanged. Thus the old word is relabeled
to [17,12,5,9,0,0,0,7,15,5]. Its final inlet remains free.
The original Fin14 carrier, reset, decoding, transitions and path theorem
are reused. No local finite certificate or path induction is repeated. -/
namespace UniformSixRelaxationProbe.FiniteSeventeenTenRowGapMonitor

open FiniteFourteenStateEightWordMonitor
  (Token State Column PackedState Observation tokenAt)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def swapNat (v : Nat) : Nat :=
  if v=8 then 17 else if v=17 then 8 else v

private theorem swapNat_involutive (v : Nat) : swapNat (swapNat v)=v := by
  by_cases h8 : v=8
  · subst v
    rfl
  · by_cases h17 : v=17
    · subst v
      rfl
    · simp only [swapNat,if_neg h8,if_neg h17]

private theorem swapNat_eq_iff (v w : Nat) : swapNat v=w ↔ v=swapNat w := by
  constructor
  · intro h
    have hs := congrArg swapNat h
    simpa only [swapNat_involutive] using hs
  · intro h
    rw [h,swapNat_involutive]

private theorem swapNat_lt19 (v : Fin 19) : swapNat v.val<19 := by
  unfold swapNat
  split
  · decide
  · split
    · decide
    · exact v.isLt

def swapValue (v : Fin 19) : Fin 19 := ⟨swapNat v.val,swapNat_lt19 v⟩

def swapToken (x : Token) : Token := ⟨swapValue x.value,x.low,x.phase⟩

def swapObservation (x : Observation) : Observation :=
  ⟨x.phase,(fun d => swapValue (x.value d)),x.low⟩

def wordValue (j : Nat) : Nat := swapNat (FiniteTenRowGapMonitor.wordValue j)

abbrev lowValue := FiniteTenRowGapMonitor.lowValue

def predicate (j : Nat) (x : Token) : Prop :=
  FiniteTenRowGapMonitor.predicate j (swapToken x)

instance (j : Nat) (x : Token) : Decidable (predicate j x) := by
  unfold predicate
  infer_instance

/-- Exact coefficient, phase and source-inlet meaning of the transported token. -/
theorem predicate_iff (j : Nat) (x : Token) :
    predicate j x ↔
      x.value.val=wordValue j ∧
      (j=0 → x.phase.val%2=0) ∧
      (j<9 → x.low.val=lowValue j) := by
  change (swapNat x.value.val=FiniteTenRowGapMonitor.wordValue j ∧
    (j=0 → x.phase.val%2=0) ∧
    (j<9 → x.low.val=FiniteTenRowGapMonitor.lowValue j)) ↔ _
  constructor
  · intro h
    exact ⟨(swapNat_eq_iff _ _).1 h.1,h.2⟩
  · intro h
    exact ⟨(swapNat_eq_iff _ _).2 h.1,h.2⟩

abbrev reset : State := FiniteTenRowGapMonitor.reset
abbrev decode := FiniteTenRowGapMonitor.decode

def delta (q : State) (x : Token) : State :=
  FiniteTenRowGapMonitor.delta q (swapToken x)

def hitCode (q : State) (x : Token) : Bool :=
  FiniteTenRowGapMonitor.hitCode q (swapToken x)

def monitorOK (q : State) (x : Token) : Prop :=
  FiniteTenRowGapMonitor.monitorOK q (swapToken x)

theorem decode_step (q : State) (x : Token) :
    decode (delta q x)=
      FinitePrefixMonitor.step 10 predicate (decode q) x :=
  FiniteTenRowGapMonitor.decode_step q (swapToken x)

theorem monitorOK_iff (q : State) (x : Token) :
    monitorOK q x ↔
      ¬FinitePrefixMonitor.hit 10 predicate (decode q) x :=
  FiniteTenRowGapMonitor.monitorOK_iff q (swapToken x)

abbrev packedReset : PackedState := FiniteTenRowGapMonitor.packedReset
abbrev packedDecode := FiniteTenRowGapMonitor.packedDecode

def packedDelta (q : PackedState) (x : Observation) : PackedState :=
  FiniteTenRowGapMonitor.packedDelta q (swapObservation x)

def packedMonitorOK (q : PackedState) (x : Observation) : Prop :=
  FiniteTenRowGapMonitor.packedMonitorOK q (swapObservation x)

def familyPredicate (d : Column) (j : Nat) (x : Observation) : Prop :=
  predicate j (tokenAt x d)

/-- The same token interpretation on each original observed column. -/
theorem family_predicate_iff (d : Column) (j : Nat) (x : Observation) :
    familyPredicate d j x ↔
      (x.value d).val=wordValue j ∧
      (j=0 → x.phase.val%2=0) ∧
      (j<9 → (x.low d).val=lowValue j) :=
  predicate_iff j (tokenAt x d)

/-- Original packed decoding, with only the incoming observation relabeled. -/
theorem packed_decode_step (q : PackedState) (x : Observation) (d : Column) :
    packedDecode (packedDelta q x) d=
      FinitePrefixMonitor.step 10 (familyPredicate d) (packedDecode q d) x :=
  FiniteTenRowGapMonitor.packed_decode_step q (swapObservation x) d

theorem packed_monitorOK_iff (q : PackedState) (x : Observation) :
    packedMonitorOK q x ↔ ∀ d : Column,
      ¬FinitePrefixMonitor.hit 10 (familyPredicate d) (packedDecode q d) x :=
  FiniteTenRowGapMonitor.packed_monitorOK_iff q (swapObservation x)

/-- Reuse the accepted finite-scan result on the relabeled observations.
There is exactly one initial reset and no reset on later transitions. -/
theorem packed_scan_noWord_admissible (xs : Nat → Observation) (n : Nat)
    (hNo : ∀ d : Column,
      FinitePrefixMonitor.NoWord 10 (familyPredicate d) xs n) :
    ∀ t, t<n →
      packedMonitorOK
        (FinitePrefixMonitor.encodedScan packedDelta packedReset xs t) (xs t) :=
  FiniteTenRowGapMonitor.packed_scan_noWord_admissible
    (fun t => swapObservation (xs t)) n hNo

/-- Arbitrary saved initial monitor states retain the original closing-seam
guarantee. No cyclic reset or hidden physical period is assumed. -/
theorem packed_path_excludes_word (xs : Nat → Observation)
    (states : Nat → PackedState)
    (hstep : ∀ t, states (t+1)=packedDelta (states t) (xs t))
    (hallow : ∀ t, packedMonitorOK (states t) (xs t))
    (d : Column) (s : Nat) :
    ¬FinitePrefixMonitor.Matches 10 (familyPredicate d) xs s :=
  FiniteTenRowGapMonitor.packed_path_excludes_word
    (fun t => swapObservation (xs t)) states hstep hallow d s

#print axioms predicate_iff
#print axioms decode_step
#print axioms monitorOK_iff
#print axioms family_predicate_iff
#print axioms packed_decode_step
#print axioms packed_monitorOK_iff
#print axioms packed_scan_noWord_admissible
#print axioms packed_path_excludes_word

end UniformSixRelaxationProbe.FiniteSeventeenTenRowGapMonitor
