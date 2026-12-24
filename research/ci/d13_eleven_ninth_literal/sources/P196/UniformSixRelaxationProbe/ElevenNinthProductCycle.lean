import P196.UniformSixRelaxationProbe.TripleZeroProductCycle
import P196.UniformSixRelaxationProbe.FiniteElevenNinthMaskProjection

/-! Exact eighth-query literal template; actual returned data required.
Result SHA256: dccdfb92cd763047e0733fde16ef8caf56e755d185e9eeae5378d9430f8e6920.
Boundary pairs are saved-table lookups. Each even window retains the
SAME ten returned values for the old body and new gap guard.
All inherited filters, the triple-zero mask and wraps remain. The new
six-row exclusion leaves source inlet5 free. The two ninth-row implications
read only source inlets6 and7; inlet8 is unrestricted. No physical realization, graph
completeness, minimal period, or P196 verdict is asserted. -/
namespace UniformSixRelaxationProbe.ElevenNinthProductCycle
open StationaryTripleCycle
open IntervalProductTwelveCycle (Column phase6 A L H FourSupport SixSupport)

abbrev Index := Fin 12

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Recorded phase-zero rotation; no returned row is changed. -/
def cycle (t : Nat) : Row :=
  [⟨11,11,11,6,0⟩,
   ⟨8,4,4,10,0⟩,
   ⟨17,8,8,8,0⟩,
   ⟨16,16,16,9,1⟩,
   ⟨14,14,14,4,0⟩,
   ⟨9,10,10,9,1⟩,
   ⟨0,2,2,0,0⟩,
   ⟨0,2,4,0,0⟩,
   ⟨0,4,8,7,0⟩,
   ⟨7,4,12,10,0⟩,
   ⟨15,9,5,9,0⟩,
   ⟨5,5,15,10,0⟩].getD (t%12) ⟨0,0,0,0,0⟩
def recordedInlet (t : Nat) : Nat :=
  [0,1,0,1,0,1,0,0,0,1,0,1].getD (t%12) 0

def window (t : Nat) : Nat → Row := fun i => cycle (t+i)

abbrev GapSupport := TripleZeroProductCycle.GapSupport
abbrev LocalChecks := TripleZeroProductCycle.LocalChecks
abbrev BaseCertificate := TripleZeroProductCycle.Certificate

abbrev NoZero := TripleZeroProductCycle.NoZero

/-- Exactly three observed columns; source inlet5 remains free. -/
def NoEleven (p : Phase) (W : Nat → Row) : Prop :=
  p.val%2=0 → ∀ c : Column,
    ¬ FiniteElevenNinthMaskProjection.ElevenPattern
      (fun i _ => A W c i) (fun i _ => L W c i) 0

noncomputable instance (p : Phase) (W : Nat → Row) : Decidable (NoEleven p W) := by
  unfold NoEleven FiniteElevenNinthMaskProjection.ElevenPattern
  infer_instance

/-- Fin3-column implications use the exact EightPrefix and source low6.
The conclusions concern low7 and coefficient8; no inlet8 occurs. -/
def NinthChecks (p : Phase) (W : Nat → Row) : Prop :=
  p.val%2=0 → ∀ c : Column,
    (FiniteNinthMaskProjection.EightPrefix (fun i _ => A W c i) 0 6 →
      L W c 6=0 → L W c 7=1 ∧ 13≤A W c 8 ∧ A W c 8≤14) ∧
    (FiniteNinthMaskProjection.EightPrefix (fun i _ => A W c i) 0 8 →
      L W c 6=1 → L W c 7=1 ∧ 17≤A W c 8 ∧ A W c 8≤18)

noncomputable instance (p : Phase) (W : Nat → Row) : Decidable (NinthChecks p W) := by
  unfold NinthChecks FiniteNinthMaskProjection.EightPrefix
  infer_instance

def Certificate (p : Phase) (W : Nat → Row) : Prop :=
  BaseCertificate p W ∧ NoEleven p W ∧ NinthChecks p W

/-- Exact returned witnesses, even-start order followed by w/z/x order. -/
def witnessData : List (List Nat) :=
  [[6,0,14,0,8,0,11,1,4,0],
   [11,0,8,1,17,0,16,1,14,0],
   [11,0,4,0,8,0,16,1,14,0],
   [8,0,11,1,4,0,9,1,0,0],
   [17,0,16,1,14,0,9,1,0,0],
   [8,0,16,1,14,0,10,1,2,0],
   [4,0,9,1,0,0,3,1,7,0],
   [14,0,9,1,0,0,0,0,0,0],
   [14,0,10,1,2,0,2,0,4,0],
   [0,0,3,1,7,0,9,1,9,0],
   [0,0,0,0,0,0,7,1,15,0],
   [2,0,2,0,4,0,4,0,9,1],
   [7,0,9,1,9,0,13,0,6,0],
   [0,0,7,1,15,0,5,1,11,0],
   [4,0,4,0,9,1,5,0,11,0],
   [9,0,13,0,6,0,14,0,8,0],
   [15,0,5,1,11,0,8,1,17,0],
   [9,1,5,0,11,0,4,0,8,0]]

def witnessRow (p : Index) (c : Column) : List Nat :=
  witnessData.getD ((p.val/2)*3+c.val) []
def witnessV (p : Index) (c : Column) (i : Nat) : Nat :=
  (witnessRow p c).getD (2*i) 0
def witnessK (p : Index) (c : Column) (i : Nat) : Nat :=
  (witnessRow p c).getD (2*i+1) 0

/-- Closed checks at supplied values; no existential decision procedure. -/
def WitnessFacts (p : Index) (c : Column) : Prop :=
  let W := window p.val
  let a := A W c
  let l := L W c
  let h := H (phase6 p.val) W c
  let v := witnessV p c
  let k := witnessK p c
  SharedPredecessorSixWithGap.WitnessBounds
    (v 0) (k 0) (v 1) (k 1) (v 2) (k 2) (v 3) (k 3) (v 4) (k 4) ∧
  SharedPredecessorSixWithGap.WitnessBody
    (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
    (l 0) (l 1) (l 2) (l 3) (l 4)
    (h 0) (h 1) (h 2) (h 3) (h 4)
    (v 0) (k 0) (v 1) (k 1) (v 2) (k 2) (v 3) (k 3) (v 4) (k 4) ∧
  EvenLargeGapTurn.EvenGapGuard (v 0) (v 1) (v 2) (v 3) (k 1)
instance (p : Index) (c : Column) : Decidable (WitnessFacts p c) := by
  unfold WitnessFacts SharedPredecessorSixWithGap.WitnessBounds
  infer_instance

private theorem literal_local_checks (p : Index) :
    LocalChecks (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index, LocalChecks (phase6 q.val) (window q.val) := by
    decide +kernel
  exact checks p

private theorem literal_witness_facts (p : Index) (c : Column)
    (he : p.val%2=0) : WitnessFacts p c := by
  have checks : ∀ q : Index, ∀ d : Column, q.val%2=0 → WitnessFacts q d := by
    decide +kernel
  exact checks p c he

private theorem literal_gap_support (p : Index) (c : Column)
    (he : p.val%2=0) : GapSupport (phase6 p.val) (window p.val) c := by
  have hf := literal_witness_facts p c he
  dsimp only [WitnessFacts] at hf
  rcases hf with ⟨hb,hbody,hgap⟩
  rcases hb with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
  exact ⟨witnessV p c 0,hv0,witnessK p c 0,hk0,
    witnessV p c 1,hv1,witnessK p c 1,hk1,
    witnessV p c 2,hv2,witnessK p c 2,hk2,
    witnessV p c 3,hv3,witnessK p c 3,hk3,
    witnessV p c 4,hv4,witnessK p c 4,hk4,hbody,hgap⟩

private theorem literal_six_support (p : Index) (c : Column)
    (he : p.val%2=0) : SixSupport (phase6 p.val) (window p.val) c := by
  exact SharedPredecessorSixWithGap.supported_implies_old
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (literal_gap_support p c he)

/-- The older four-row support uses the first three states of this same
saved six-row witness; no older support solver is repeated. -/
private theorem literal_four_support (p : Index) (c : Column)
    (he : p.val%2=0) : FourSupport (phase6 p.val) (window p.val) c := by
  have hs := literal_six_support p c he
  rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
    _v3,_hv3,_k3,_hk3,_v4,_hv4,_k4,_hk4,hrest⟩
  rcases hrest with ⟨hl0,hl1,hl2,_hl3,_hl4,he0,he2,_he4,hi0,hi1,ho1,_rest⟩
  exact ⟨⟨v0,hv0⟩,⟨k0,hk0⟩,⟨v1,hv1⟩,⟨k1,hk1⟩,
    ⟨v2,hv2⟩,⟨k2,hk2⟩,hl0,hl1,hl2,he0,he2,hi0,hi1,ho1⟩

private theorem literal_recorded_inlets (p : Index) :
    lowWCarry (cycle p.val)=recordedInlet p.val := by
  have checks : ∀ q : Index, lowWCarry (cycle q.val)=recordedInlet q.val := by
    decide +kernel
  exact checks p

private theorem phase6_parity (t : Nat) : (phase6 t).val%2=t%2 := by
  change (t%6)%2=t%2
  exact Nat.mod_mod_of_dvd t (by decide : 2∣6)

/-- Every start, column, inherited predicate, and closing wrap. -/
private theorem literal_gap_certificate (p : Index) :
    TripleZeroProductCycle.BaseCertificate (phase6 p.val) (window p.val) := by
  have hold : TwelveHiddenProductCycle.Certificate (phase6 p.val) (window p.val) := by
    refine ⟨⟨⟨(literal_local_checks p).1.1.1,?_⟩,?_⟩,?_⟩
    · intro he c
      rw [phase6_parity] at he
      exact ⟨literal_four_support p c he,literal_six_support p c he⟩
    · intro he c
      exact (literal_local_checks p).1.1.2 c he
    · intro he c
      exact (literal_local_checks p).1.2 c he
  refine ⟨hold,?_⟩
  intro he c
  have hp : p.val%2=0 := by simpa only [phase6_parity] using he
  exact ⟨literal_gap_support p c hp,(literal_local_checks p).2 c he⟩

private theorem literal_base_certificate (p : Index) :
    BaseCertificate (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index, NoZero (phase6 q.val) (window q.val) := by
    decide +kernel
  exact ⟨literal_gap_certificate p,checks p⟩

theorem literal_certificate (p : Index) :
    Certificate (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index,
      NoEleven (phase6 q.val) (window q.val) ∧
      NinthChecks (phase6 q.val) (window q.val) := by
    decide +kernel
  exact ⟨literal_base_certificate p,(checks p).1,(checks p).2⟩

private theorem cycle_mod_add (t i : Nat) : cycle (t%12+i)=cycle (t+i) := by
  simp only [cycle,Nat.add_mod,Nat.mod_mod]

private theorem window_mod (t : Nat) : window (t%12)=window t := by
  funext i
  exact cycle_mod_add t i

private theorem phase6_mod (t : Nat) : phase6 (t%12)=phase6 t := by
  apply Fin.eq_of_val_eq
  exact Nat.mod_mod_of_dvd t (by decide : 6∣12)

/-- The boundary-pair table has exactly the original recorded low ports,
including the period-to-zero wrap. -/
theorem infinite_recorded_inlets (t : Nat) :
    lowWCarry (cycle t)=recordedInlet t := by
  have hf := literal_recorded_inlets ⟨t%12,Nat.mod_lt _ (by decide)⟩
  simpa only [cycle,recordedInlet,Nat.mod_mod] using hf

/-- Infinite recurrence is recurrence of the finite relaxation only. -/
theorem infinite_certificate (t : Nat) :
    Certificate (phase6 t) (fun i => cycle (t+i)) := by
  have hf := literal_certificate ⟨t%12,Nat.mod_lt _ (by decide)⟩
  change Certificate (phase6 (t%12)) (window (t%12)) at hf
  simpa only [phase6_mod,window_mod,window] using hf

theorem cycle_periodic (t : Nat) : cycle (t+12)=cycle t := by
  simp only [cycle,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

theorem recurrent_nonreference (k : Nat) :
    (cycle (12*k+0)).x≠uniform (12*k+0) := by
  have hm : (12*k+0)%12=0 := by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,
      Nat.zero_mod,Nat.zero_add,show 0%12=0 by decide]
  have hu : (12*k+0)%6=0%6 := by
    simp only [Nat.add_mod,Nat.mul_mod,show 12%6=0 by decide,
      Nat.zero_mul,Nat.zero_mod,Nat.zero_add]
  have h0 : (cycle 0).x≠uniform 0 := by decide +kernel
  simpa only [cycle,uniform,hm,hu,show 0%12=0 by decide] using h0

theorem recurrent_relaxation_witness :
    ∃ W : Nat → Row,
      (∀ t, Certificate (phase6 t) (fun i => W (t+i))) ∧
      (∀ t, W (t+12)=W t) ∧
      (∀ t, lowWCarry (W t)=recordedInlet t) ∧
      ∀ k, (W (12*k+0)).x≠uniform (12*k+0) :=
  ⟨cycle,infinite_certificate,cycle_periodic,infinite_recorded_inlets,recurrent_nonreference⟩

#print axioms literal_certificate
#print axioms infinite_certificate
#print axioms infinite_recorded_inlets
#print axioms cycle_periodic
#print axioms recurrent_nonreference
#print axioms recurrent_relaxation_witness
end UniformSixRelaxationProbe.ElevenNinthProductCycle
