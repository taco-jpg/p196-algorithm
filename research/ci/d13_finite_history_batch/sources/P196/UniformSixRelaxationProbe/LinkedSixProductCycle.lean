import P196.UniformSixRelaxationProbe.ElevenSixteenHighTailProductCycle
import P196.UniformSixRelaxationProbe.FiniteLinkedMaskProjection

/-! Exact eleventh-query Linked literal template; actual returned data required.
Result SHA256: 74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8.
The entire tenth Certificate is retained. Each even-start column window
uses its exact cached twenty-one values for BOTH predecessor layers and
both gap guards. No existential search is evaluated. The inner high ports
are (v_i+h_i)/10, and no inlet/high is requested at the target row.
Shared hidden values are shared within their own six-row window only.
This certifies an abstract recurrent relaxation, not physical realization,
saved-graph completeness, SCC counts, minimal period, or P196. -/
namespace UniformSixRelaxationProbe.LinkedSixProductCycle
open StationaryTripleCycle
open IntervalProductTwelveCycle (Column phase6 A L H FourSupport SixSupport)

abbrev Index := Fin 12

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def cycle (t : Nat) : Row :=
  [⟨11,11,11,9,1⟩,
   ⟨2,4,4,0,0⟩,
   ⟨4,8,8,2,0⟩,
   ⟨6,12,16,10,0⟩,
   ⟨14,5,14,4,0⟩,
   ⟨9,10,10,9,1⟩,
   ⟨0,2,2,0,0⟩,
   ⟨0,2,4,0,0⟩,
   ⟨0,4,8,7,0⟩,
   ⟨7,4,12,10,0⟩,
   ⟨15,9,5,9,0⟩,
   ⟨5,5,15,10,0⟩].getD (t%12) ⟨0,0,0,0,0⟩
def recordedInlet (t : Nat) : Nat :=
  [1,0,0,1,0,1,0,0,0,1,0,1].getD (t%12) 0

def window (t : Nat) : Nat → Row := fun i => cycle (t+i)

abbrev GapSupport := ElevenSixteenHighTailProductCycle.GapSupport
abbrev LocalChecks := ElevenSixteenHighTailProductCycle.LocalChecks
abbrev BaseCertificate := ElevenSixteenHighTailProductCycle.BaseCertificate
abbrev NoZero := ElevenSixteenHighTailProductCycle.NoZero
abbrev NoEleven := ElevenSixteenHighTailProductCycle.NoEleven
abbrev NinthChecks := ElevenSixteenHighTailProductCycle.NinthChecks
abbrev NoSixteen := ElevenSixteenHighTailProductCycle.NoSixteen
abbrev NoHighTail := ElevenSixteenHighTailProductCycle.NoHighTail

def LinkedSupport (p : Phase) (W : Nat → Row) (c : Column) : Prop :=
  SharedPredecessorSixLinked.Supported
    (A W c 0) (A W c 1) (A W c 2) (A W c 3) (A W c 4) (A W c 5)
    (L W c 0) (L W c 1) (L W c 2) (L W c 3) (L W c 4)
    (H p W c 0) (H p W c 1) (H p W c 2) (H p W c 3) (H p W c 4)

/-- Every old conjunct plus the full linked relation on all three columns. -/
def Certificate (p : Phase) (W : Nat → Row) : Prop :=
  ElevenSixteenHighTailProductCycle.Certificate p W ∧
    (p.val%2=0 → ∀ c : Column, LinkedSupport p W c)

/-- Exact cached order: v0,k0,...,v4,k4,v5,n0,j0,...,n4,j4. -/
def linkedWitnessData : List (List Nat) :=
  [[9,1,1,0,2,1,12,0,4,0,5,10,0,4,1,9,1,0,0,1,0],
   [11,0,2,0,4,0,6,1,14,0,4,0,0,1,0,2,0,9,1,9,0],
   [11,0,4,0,8,0,12,0,5,0,14,2,0,2,0,4,0,4,0,9,0],
   [2,1,12,0,4,0,9,1,0,0,0,9,1,2,0,5,0,9,1,0,0],
   [4,0,6,1,14,0,9,1,0,0,0,2,1,12,0,4,0,9,1,0,0],
   [8,0,12,0,5,1,10,1,2,0,2,4,0,6,1,14,0,9,1,0,0],
   [4,0,9,1,0,0,3,1,7,0,16,5,0,11,0,3,0,9,1,9,0],
   [14,0,9,1,0,0,0,0,0,0,0,4,0,9,1,0,0,0,0,0,0],
   [5,0,10,1,2,0,2,0,4,0,4,5,0,9,1,0,0,0,0,0,0],
   [0,0,3,1,7,0,9,1,9,0,9,3,0,11,0,2,0,9,1,9,0],
   [0,0,0,0,0,0,7,1,15,0,5,0,0,3,1,7,0,9,1,9,0],
   [2,0,2,0,4,0,4,0,9,1,9,0,0,0,0,0,0,4,1,9,1],
   [7,0,9,1,9,0,9,1,9,1,0,2,0,9,1,9,0,9,1,9,1],
   [0,0,7,1,15,0,5,1,11,0,1,7,0,9,1,9,0,9,1,9,0],
   [4,0,4,0,9,1,5,0,11,1,3,0,0,7,1,15,0,5,0,10,0],
   [9,0,9,1,9,1,1,0,2,0,2,9,0,15,0,10,0,0,0,0,0],
   [15,0,5,1,11,0,2,0,4,0,6,9,0,10,0,0,0,1,0,2,0],
   [9,1,5,0,11,1,4,0,8,0,10,15,0,5,1,11,0,1,0,2,0]]

def linkedWitnessRow (p : Index) (c : Column) : List Nat :=
  linkedWitnessData.getD ((p.val/2)*3+c.val) []
def linkedValue (p : Index) (c : Column) (i : Nat) : Nat :=
  (linkedWitnessRow p c).getD i 0

/-- Closed checks at supplied values; no existential decision procedure. -/
def LinkedWitnessFacts (p : Index) (c : Column) : Prop :=
  let W := window p.val
  let a := A W c
  let l := L W c
  let h := H (phase6 p.val) W c
  let w := linkedValue p c
  SharedPredecessorSixLinked.WitnessBounds
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (w 6) (w 7) (w 8) (w 9) (w 10)
    (w 11) (w 12) (w 13) (w 14) (w 15)
    (w 16) (w 17) (w 18) (w 19) (w 20) ∧
  SharedPredecessorSixLinked.WitnessBody
    (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)
    (l 0) (l 1) (l 2) (l 3) (l 4)
    (h 0) (h 1) (h 2) (h 3) (h 4)
    (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
    (w 6) (w 7) (w 8) (w 9) (w 10)
    (w 11) (w 12) (w 13) (w 14) (w 15)
    (w 16) (w 17) (w 18) (w 19) (w 20)

instance (p : Index) (c : Column) : Decidable (LinkedWitnessFacts p c) := by
  dsimp only [LinkedWitnessFacts,SharedPredecessorSixLinked.WitnessBounds,
    SharedPredecessorSixWithGap.WitnessBounds]
  infer_instance

private theorem literal_local_checks (p : Index) :
    LocalChecks (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index, LocalChecks (phase6 q.val) (window q.val) := by
    decide +kernel
  exact checks p

private theorem literal_linked_witness_facts (p : Index) (c : Column)
    (he : p.val%2=0) : LinkedWitnessFacts p c := by
  have checks : ∀ q : Index, ∀ d : Column,
      q.val%2=0 → LinkedWitnessFacts q d := by
    decide +kernel
  exact checks p c he

private theorem literal_linked_support (p : Index) (c : Column)
    (he : p.val%2=0) : LinkedSupport (phase6 p.val) (window p.val) c := by
  have hf := literal_linked_witness_facts p c he
  dsimp only [LinkedWitnessFacts] at hf
  rcases hf with ⟨hb,hbody⟩
  rcases hb with ⟨hv,hv5,hn⟩
  rcases hv with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4⟩
  rcases hn with ⟨hn0,hj0,hn1,hj1,hn2,hj2,hn3,hj3,hn4,hj4⟩
  exact ⟨linkedValue p c 0,hv0,linkedValue p c 1,hk0,
    linkedValue p c 2,hv1,linkedValue p c 3,hk1,
    linkedValue p c 4,hv2,linkedValue p c 5,hk2,
    linkedValue p c 6,hv3,linkedValue p c 7,hk3,
    linkedValue p c 8,hv4,linkedValue p c 9,hk4,
    linkedValue p c 10,hv5,
    linkedValue p c 11,hn0,linkedValue p c 12,hj0,
    linkedValue p c 13,hn1,linkedValue p c 14,hj1,
    linkedValue p c 15,hn2,linkedValue p c 16,hj2,
    linkedValue p c 17,hn3,linkedValue p c 18,hj3,
    linkedValue p c 19,hn4,linkedValue p c 20,hj4,hbody⟩

/-- The same linked witness supplies the older outer body and gap guard. -/
private theorem literal_gap_support (p : Index) (c : Column)
    (he : p.val%2=0) : GapSupport (phase6 p.val) (window p.val) c := by
  exact SharedPredecessorSixLinked.supported_implies_outer
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (literal_linked_support p c he)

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

private theorem literal_old_certificate (p : Index) :
    ElevenSixteenHighTailProductCycle.Certificate (phase6 p.val) (window p.val) := by
  have checks : ∀ q : Index,
      NoEleven (phase6 q.val) (window q.val) ∧
      NinthChecks (phase6 q.val) (window q.val) ∧
      NoSixteen (phase6 q.val) (window q.val) ∧
      NoHighTail (phase6 q.val) (window q.val) := by
    decide +kernel
  exact ⟨⟨⟨literal_base_certificate p,(checks p).1,(checks p).2.1⟩,
      (checks p).2.2.1⟩,(checks p).2.2.2⟩

theorem literal_certificate (p : Index) :
    Certificate (phase6 p.val) (window p.val) := by
  refine ⟨literal_old_certificate p,?_⟩
  intro he c
  have hp : p.val%2=0 := by
    simpa only [phase6_parity] using he
  exact literal_linked_support p c hp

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
end UniformSixRelaxationProbe.LinkedSixProductCycle
