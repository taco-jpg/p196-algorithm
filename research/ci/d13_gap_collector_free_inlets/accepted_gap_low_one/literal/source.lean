import P196.UniformSixRelaxationProbe.HighInletProductTwelveCycle
import P196.UniformSixRelaxationProbe.EvenEightTwelveHidden

/-! The new twelve-row literal returned by the once-only twelve-hidden
word product, result2391bdd/SHAe4a28bbc. Generic inherited predicates
are reused from accepted HighInletProductTwelveCycle; its older literal
and all historical failed sources remain separate.

All twelve edge-local boundary pairs and all eighteen five-state
witnesses are exact saved lookups in data853daab9/SHA7b800137. No
existential search, graph generation, or SCC calculation occurs here.
The same hidden states are retained inside each support window, not
identified across different windows. The new predicate is the exact
accepted9da0 forbidden word, including its first eleven low inlets and
no final-inlet premise. This abstract witness does not claim physical
realization, graph coverage, or a periodic physical hidden column. -/
namespace UniformSixRelaxationProbe.TwelveHiddenProductCycle
open StationaryTripleCycle
open IntervalProductTwelveCycle (Index Column phase6 A L H FourSupport SixSupport)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Phase-zero rotation of the exact returned literal; no row was changed. -/
def cycle (t : Nat) : Row :=
  [⟨11,11,11,2,0⟩,
   ⟨4,4,4,0,0⟩,
   ⟨8,8,8,17,0⟩,
   ⟨16,16,16,9,1⟩,
   ⟨14,14,14,4,0⟩,
   ⟨9,10,10,9,1⟩,
   ⟨0,2,2,0,0⟩,
   ⟨0,2,4,0,0⟩,
   ⟨0,4,8,7,0⟩,
   ⟨7,4,12,10,0⟩,
   ⟨15,9,5,9,0⟩,
   ⟨5,5,15,10,0⟩].getD (t%12) ⟨0,0,0,0,0⟩

/-- Exact recorded low ports into the first retained coordinate. -/
def recordedInlet (t : Nat) : Nat :=
  [0,0,1,1,0,1,0,0,0,1,0,1].getD (t%12) 0

def window (t : Nat) : Nat → Row := fun i => cycle (t+i)

/-- Exact accepted twelve-row exclusion. Only eleven source inlets
occur; the twelfth row's inlet is unrestricted. -/
def TwelveHidden (a l : Nat → Nat) : Prop :=
  ¬(a 0=8 ∧ a 1=12 ∧ a 2=5 ∧ a 3=9 ∧ a 4=0 ∧ a 5=0 ∧
    a 6=0 ∧ a 7=7 ∧ a 8=15 ∧ a 9=5 ∧ a 10=11 ∧ a 11=4 ∧
    l 0=1 ∧ l 1=0 ∧ l 2=1 ∧ l 3=1 ∧ l 4=0 ∧ l 5=0 ∧
    l 6=0 ∧ l 7=1 ∧ l 8=0 ∧ l 9=1 ∧ l 10=0)

instance (a l : Nat → Nat) : Decidable (TwelveHidden a l) := by
  unfold TwelveHidden
  infer_instance

/-- Retain every earlier actual graph-construction predicate. -/
def LocalChecks (p : Phase) (W : Nat → Row) : Prop :=
  HighInletProductTwelveCycle.LocalChecks p W ∧
  ∀ c : Column, p.val%2=0 → TwelveHidden (A W c) (L W c)

instance (p : Phase) (W : Nat → Row) : Decidable (LocalChecks p W) := by
  unfold LocalChecks
  infer_instance

/-- The inherited certificate includes the HighInlet exclusion, both
eight-row intervals, old odd/even filters, and four/six-row support.
Add precisely the new twelve-row predicate on all three columns. -/
def Certificate (p : Phase) (W : Nat → Row) : Prop :=
  HighInletProductTwelveCycle.Certificate p W ∧
  (p.val%2=0 → ∀ c : Column, TwelveHidden (A W c) (L W c))

/-- Existing saved642a witnesses, in even-start order0,2,4,6,8,10,
then column order w,z,x; each row is v0,k0,...,v4,k4. -/
def witnessData : List (List Nat) :=
  [[2,0,8,1,17,0,11,1,4,0],
   [11,0,4,0,8,0,16,1,14,0],
   [11,0,4,0,8,0,16,1,14,0],
   [17,0,11,1,4,0,9,1,0,0],
   [8,0,16,1,14,0,9,1,0,0],
   [8,0,16,1,14,0,10,1,2,0],
   [4,0,9,1,0,0,3,1,7,0],
   [14,0,9,1,0,0,0,0,0,0],
   [14,0,10,1,2,0,2,0,4,0],
   [0,0,3,1,7,0,9,1,9,0],
   [0,0,0,0,0,0,7,1,15,0],
   [2,0,2,0,4,0,4,0,9,1],
   [7,0,9,1,9,0,11,0,2,0],
   [0,0,7,1,15,0,5,1,11,0],
   [4,0,4,0,9,1,5,0,11,0],
   [9,0,11,0,2,0,8,1,17,0],
   [15,0,5,1,11,0,4,0,8,0],
   [9,1,5,0,11,0,4,0,8,0]]

def witnessRow (p : Index) (c : Column) : List Nat :=
  witnessData.getD ((p.val/2)*3+c.val) []
def witnessV (p : Index) (c : Column) (i : Nat) : Nat :=
  (witnessRow p c).getD (2*i) 0
def witnessK (p : Index) (c : Column) (i : Nat) : Nat :=
  (witnessRow p c).getD (2*i+1) 0

/-- The body of the accepted six-row predicate at the supplied literal
witnesses. There is no existential quantifier or search in this check. -/
def WitnessFacts (p : Index) (c : Column) : Prop :=
  let W := window p.val
  let a := A W c
  let l := L W c
  let h := H (phase6 p.val) W c
  let v := witnessV p c
  let k := witnessK p c
  v 0<19 ∧ k 0<2 ∧ v 1<19 ∧ k 1<2 ∧ v 2<19 ∧ k 2<2 ∧
  v 3<19 ∧ k 3<2 ∧ v 4<19 ∧ k 4<2 ∧
  l 0=(v 0+k 0)/10 ∧ l 1=(v 1+k 1)/10 ∧
  l 2=(v 2+k 2)/10 ∧ l 3=(v 3+k 3)/10 ∧ l 4=(v 4+k 4)/10 ∧
  a 1=(a 0+l 0)%10+(v 0+h 0)%10 ∧
  a 3=(a 2+l 2)%10+(v 2+h 2)%10 ∧
  a 5=(a 4+l 4)%10+(v 4+h 4)%10 ∧
  (v 0+k 0)%10≤v 1 ∧ v 1≤(v 0+k 0)%10+9 ∧
  v 2=(v 1+k 1)%10+(v 1+h 1)%10 ∧
  (v 2+k 2)%10≤v 3 ∧ v 3≤(v 2+k 2)%10+9 ∧
  v 4=(v 3+k 3)%10+(v 3+h 3)%10 ∧
  (10≤v 1 → v 1≤14 → v 2=2*(v 1-10) → 2*(v 1-10)+1≤v 3) ∧
  (4≤v 1 → v 1≤8 → v 2=2*v 1+2 → v 3≤2*v 1+1)

instance (p : Index) (c : Column) : Decidable (WitnessFacts p c) := by
  unfold WitnessFacts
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

private theorem literal_six_support (p : Index) (c : Column)
    (he : p.val%2=0) : SixSupport (phase6 p.val) (window p.val) c := by
  have hf := literal_witness_facts p c he
  dsimp only [WitnessFacts] at hf
  rcases hf with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4,hrest⟩
  exact ⟨witnessV p c 0,hv0,witnessK p c 0,hk0,
    witnessV p c 1,hv1,witnessK p c 1,hk1,
    witnessV p c 2,hv2,witnessK p c 2,hk2,
    witnessV p c 3,hv3,witnessK p c 3,hk3,
    witnessV p c 4,hv4,witnessK p c 4,hk4,hrest⟩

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

/-- All twelve starts and all wrap windows satisfy the full displayed
finite relaxation. Finite support witnesses are supplied explicitly. -/
theorem literal_certificate (p : Index) :
    Certificate (phase6 p.val) (window p.val) := by
  refine ⟨⟨⟨(literal_local_checks p).1.1,?_⟩,?_⟩,?_⟩
  · intro he c
    rw [phase6_parity] at he
    exact ⟨literal_four_support p c he,literal_six_support p c he⟩
  · intro he c
    exact (literal_local_checks p).1.2 c he
  · intro he c
    exact (literal_local_checks p).2 c he

private theorem cycle_mod_add (t i : Nat) : cycle (t%12+i)=cycle (t+i) := by
  simp only [cycle,Nat.add_mod,Nat.mod_mod]

private theorem window_mod (t : Nat) : window (t%12)=window t := by
  funext i
  exact cycle_mod_add t i

private theorem phase6_mod (t : Nat) : phase6 (t%12)=phase6 t := by
  apply Fin.eq_of_val_eq
  exact Nat.mod_mod_of_dvd t (by decide : 6∣12)

/-- The boundary-pair table has exactly the original recorded low ports,
including the twelve-to-zero wrap. -/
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
    (cycle (12*k)).x≠uniform (12*k) := by
  have hm : (12*k)%12=0 := by
    simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
  have hu : (12*k)%6=0 := by
    simp only [Nat.mul_mod,show 12%6=0 by decide,Nat.zero_mul,Nat.zero_mod]
  have h0 : (cycle 0).x≠uniform 0 := by decide +kernel
  simpa only [cycle,uniform,hm,hu] using h0

/-- An explicit recurrent nonreference walk satisfying every displayed
local filter. Graph counts, SCC classification, saved-domain coverage,
and any physical realization remain outside this theorem. -/
theorem recurrent_relaxation_witness :
    ∃ W : Nat → Row,
      (∀ t, Certificate (phase6 t) (fun i => W (t+i))) ∧
      (∀ t, W (t+12)=W t) ∧
      (∀ t, lowWCarry (W t)=recordedInlet t) ∧
      ∀ k, (W (12*k)).x≠uniform (12*k) :=
  ⟨cycle,infinite_certificate,cycle_periodic,infinite_recorded_inlets,recurrent_nonreference⟩

#print axioms literal_certificate
#print axioms infinite_certificate
#print axioms infinite_recorded_inlets
#print axioms cycle_periodic
#print axioms recurrent_nonreference
#print axioms recurrent_relaxation_witness
end UniformSixRelaxationProbe.TwelveHiddenProductCycle
