import P196.UniformSixRelaxationProbe.StationaryTripleCycle
import P196.UniformSixRelaxationProbe.SharedPredecessorWindow
import P196.UniformSixRelaxationProbe.SharedPredecessorSix
import P196.UniformSixRelaxationProbe.EvenEightSharedDepth
import P196.UniformSixRelaxationProbe.EvenEightSixteenTurn

/-! The successor twelve-row literal returned by the once-only
EightSixteen interval product of the saved Eight-interval product.
Both accepted eight-row interval predicates are retained. This file
checks the literal and all actual graph-construction predicates, not
graph construction, SCC counts, or completeness of the saved159 domain.
The earlier uncompiled source09266 remains preserved separately.

Every boundary pair below is a direct lookup in the saved input table.
Every five-state support below is a direct lookup in saved642a; no
existential support search is performed by this proof.  Row.v/inlet are
edge-local witnesses without an update law.  The five hidden states are
shared within each six-row window, not identified across windows.
There is no physical realization or hidden physical period claim. -/
namespace UniformSixRelaxationProbe.IntervalProductTwelveCycle
open StationaryTripleCycle

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev Index := Fin 12
abbrev Column := Fin 3

def phase6 (t : Nat) : Phase := ⟨t%6,Nat.mod_lt _ (by decide)⟩

/-- Phase-zero rotation of the exact returned literal; no row was changed. -/
def cycle (t : Nat) : Row :=
  [⟨11,11,11,2,0⟩,
   ⟨4,4,4,0,0⟩,
   ⟨8,8,8,8,0⟩,
   ⟨16,16,16,9,1⟩,
   ⟨14,14,14,13,0⟩,
   ⟨9,10,10,9,1⟩,
   ⟨0,2,2,0,0⟩,
   ⟨0,2,4,0,0⟩,
   ⟨0,4,8,7,0⟩,
   ⟨7,4,12,10,0⟩,
   ⟨15,9,5,9,0⟩,
   ⟨5,5,15,10,0⟩].getD (t%12) ⟨0,0,0,0,0⟩

/-- The saved actual low ports into the first retained coordinate. -/
def recordedInlet (t : Nat) : Nat :=
  [0,0,0,1,1,1,0,0,0,1,0,1].getD (t%12) 0

def window (t : Nat) : Nat → Row := fun i => cycle (t+i)

def value (s : Row) (c : Column) : Nat :=
  if c.val=0 then s.w else if c.val=1 then s.z else s.x

def low (s : Row) (c : Column) : Nat :=
  if c.val=0 then lowWCarry s
  else if c.val=1 then lowZCarry s else lowXCarry s

def shift (p : Phase) (i : Nat) : Phase :=
  ⟨(p.val+i)%6,Nat.mod_lt _ (by decide)⟩

def high (p : Phase) (s : Row) (c : Column) : Nat :=
  if c.val=0 then highWCarry p s
  else if c.val=1 then highZCarry p s else highXCarry p s

def right (p : Phase) (s : Row) (c : Column) : Nat :=
  if c.val=0 then s.z else if c.val=1 then s.x else uniform p.val

def A (W : Nat → Row) (c : Column) (i : Nat) : Nat := value (W i) c
def L (W : Nat → Row) (c : Column) (i : Nat) : Nat := low (W i) c
def H (p : Phase) (W : Nat → Row) (c : Column) (i : Nat) : Nat :=
  high (shift p i) (W i) c
def R (p : Phase) (W : Nat → Row) (c : Column) (i : Nat) : Nat :=
  right (shift p i) (W i) c

/-- Earlier small-jump output mask, retained even though the later seed
mask makes its antecedent impossible in this finite relaxation. -/
def SmallJump (a b c d r : Nat) : Prop :=
  a≤3 → b=a+10 → c=2*a+1 → r≤8 → d=2*a+1

def OuterFourSix (a b c d e : Nat) : Prop :=
  a=4 → b=6 → c=14 → d=10 → e≤1

def NoNineSeed (a b l0 l1 h0 h1 : Nat) : Prop :=
  ¬(a=9 ∧ b=9 ∧ l0=1 ∧ l1=1 ∧ h0=0 ∧ h1=1)

def NoSmallJumpSeed (a b c r : Nat) : Prop :=
  ¬(b=a+10 ∧ c=2*a+1 ∧ r≤8)

/-- Both accepted zero-inlet consequences, including hidden_growth when
the third observed coefficient is below ten. -/
def ZeroEnvelope (a b y n l0 l1 l2 : Nat) : Prop :=
  a≤8 → b≤8 → l0=0 → l1=0 → l2=0 →
    (a≤b ∧ b≤a+4) ∧
    (10≤y → n=y-10 ∨ y-9+2*(b-a)≤n)

/-- Exact Eight interval mask.  The last row has no inlet premise. -/
def EightInterval (a l : Nat → Nat) : Prop :=
  a 0=11 → a 1=2 → a 2=4 → a 3=6 → a 4=14 → a 5=9 → a 6=0 →
  l 0=0 → l 1=0 → l 2=0 → l 3=1 → l 4=0 → l 5=1 → l 6=0 →
  7≤a 7 ∧ a 7≤9

/-- Exact successor EightSixteen mask. Only the first seven low ports
are constrained; the eighth row has no low-inlet hypothesis. -/
def EightSixteenInterval (a l : Nat → Nat) : Prop :=
  a 0=8 → a 1=16 → a 2=14 → a 3=9 → a 4=0 → a 5=0 → a 6=0 →
  l 0=0 → l 1=1 → l 2=0 → l 3=1 → l 4=0 → l 5=0 → l 6=0 →
  2≤a 7 ∧ a 7≤6

def ExtraEven (p : Phase) (W : Nat → Row) (c : Column) : Prop :=
  let a := A W c
  let l := L W c
  let h := H p W c
  SmallJump (a 0) (a 1) (a 2) (a 3) (R p W c 1) ∧
  OuterFourSix (a 0) (a 1) (a 2) (a 3) (a 4) ∧
  NoNineSeed (a 0) (a 1) (l 0) (l 1) (h 0) (h 1) ∧
  NoSmallJumpSeed (a 0) (a 1) (a 2) (R p W c 1) ∧
  ZeroEnvelope (a 0) (a 1) (a 2) (a 3) (l 0) (l 1) (l 2) ∧
  EightInterval a l ∧ EightSixteenInterval a l

instance (p : Phase) (W : Nat → Row) (c : Column) :
    Decidable (ExtraEven p W c) := by
  letI : Decidable
      (SmallJump (A W c 0) (A W c 1) (A W c 2) (A W c 3) (R p W c 1)) := by
    unfold SmallJump
    infer_instance
  letI : Decidable
      (OuterFourSix (A W c 0) (A W c 1) (A W c 2) (A W c 3) (A W c 4)) := by
    unfold OuterFourSix
    infer_instance
  letI : Decidable
      (NoNineSeed (A W c 0) (A W c 1) (L W c 0) (L W c 1)
        (H p W c 0) (H p W c 1)) := by
    unfold NoNineSeed
    infer_instance
  letI : Decidable
      (NoSmallJumpSeed (A W c 0) (A W c 1) (A W c 2) (R p W c 1)) := by
    unfold NoSmallJumpSeed
    infer_instance
  letI : Decidable
      (ZeroEnvelope (A W c 0) (A W c 1) (A W c 2) (A W c 3)
        (L W c 0) (L W c 1) (L W c 2)) := by
    unfold ZeroEnvelope
    infer_instance
  letI : Decidable (EightInterval (A W c) (L W c)) := by
    unfold EightInterval
    infer_instance
  letI : Decidable (EightSixteenInterval (A W c) (L W c)) := by
    unfold EightSixteenInterval
    infer_instance
  unfold ExtraEven
  dsimp only
  infer_instance

/-- Old three/five-row odd filters and even-nine interval are the exact
accepted StationaryTripleCycle.Filters definitions, not new substitutes. -/
def LocalChecks (p : Phase) (W : Nat → Row) : Prop :=
  Step p (W 0) (W 1) ∧
  Filters p (W 0) (W 1) (W 2) (W 3) (W 4) ∧
  ∀ c : Column, p.val%2=0 → ExtraEven p W c

instance (p : Phase) (W : Nat → Row) : Decidable (LocalChecks p W) := by
  unfold LocalChecks
  infer_instance

def FourSupport (p : Phase) (W : Nat → Row) (c : Column) : Prop :=
  SharedPredecessorWindow.Supported
    (A W c 0) (A W c 1) (A W c 2) (A W c 3)
    (L W c 0) (L W c 1) (L W c 2)
    (H p W c 0) (H p W c 1) (H p W c 2)

def SixSupport (p : Phase) (W : Nat → Row) (c : Column) : Prop :=
  SharedPredecessorSix.Supported
    (A W c 0) (A W c 1) (A W c 2) (A W c 3) (A W c 4) (A W c 5)
    (L W c 0) (L W c 1) (L W c 2) (L W c 3) (L W c 4)
    (H p W c 0) (H p W c 1) (H p W c 2) (H p W c 3) (H p W c 4)

def Certificate (p : Phase) (W : Nat → Row) : Prop :=
  LocalChecks p W ∧
  (p.val%2=0 → ∀ c : Column, FourSupport p W c ∧ SixSupport p W c)

/-- Eighteen saved witnesses, in even-start order 0,2,4,6,8,10, then
column order w,z,x. Each row lists v0,k0,...,v4,k4. -/
def witnessData : List (List Nat) :=
  [[2,0,4,0,8,0,16,0,13,0],
   [11,0,4,0,8,0,16,1,14,0],
   [11,0,4,0,8,0,16,1,14,0],
   [8,0,16,0,13,0,9,1,0,0],
   [8,0,16,1,14,0,9,1,0,0],
   [8,0,16,1,14,0,10,1,2,0],
   [13,0,9,1,0,0,3,1,7,0],
   [14,0,9,1,0,0,0,0,0,0],
   [14,0,10,1,2,0,2,0,4,0],
   [0,0,3,1,7,0,9,1,9,0],
   [0,0,0,0,0,0,7,1,15,0],
   [2,0,2,0,4,0,4,0,9,1],
   [7,0,9,1,9,0,11,0,2,0],
   [0,0,7,1,15,0,5,1,11,0],
   [4,0,4,0,9,1,5,0,11,0],
   [9,0,11,0,2,0,4,0,8,0],
   [15,0,5,1,11,0,4,0,8,0],
   [9,1,5,0,11,0,4,0,8,0]]

def witnessRow (p : Index) (c : Column) : List Nat :=
  witnessData.getD ((p.val/2)*3+c.val) []
def witnessV (p : Index) (c : Column) (i : Nat) : Nat :=
  (witnessRow p c).getD (2*i) 0
def witnessK (p : Index) (c : Column) (i : Nat) : Nat :=
  (witnessRow p c).getD (2*i+1) 0

/-- The body of the accepted six-state predicate at the supplied literal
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
  refine ⟨literal_local_checks p,?_⟩
  intro he c
  rw [phase6_parity] at he
  exact ⟨literal_four_support p c he,literal_six_support p c he⟩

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
end UniformSixRelaxationProbe.IntervalProductTwelveCycle
