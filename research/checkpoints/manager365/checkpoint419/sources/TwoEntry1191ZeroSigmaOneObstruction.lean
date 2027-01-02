import P196.Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
import P196.Direct196Overflow.MaskPopulation

/-!
SOURCE_ONLY_UNCOMPILED.
The actual sigma1 refinement retains the complete supplied image first.
Its head7 source is high at coefficient2, so an all-low-source implication
cannot be inserted as a closing premise. Any later physical control in this
module is distinct from an actual196 occurrence or the original G_K2 goal.
-/
namespace Direct196Nongrowth.TwoEntry1191ZeroSigmaOneObstruction

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroPairExcluded
open Direct196History100

set_option autoImplicit false
set_option Elab.async false

/-- The supplied actual u is retained, with both tau alternatives.
No new earlier row or first-event witness is selected. -/
theorem same_sigma_one_image_third
    (t K : Nat) (v : Nat → Nat) (room : 5≤K)
    (ports : GrowingFiveNineTenNineAt (columnSum v K) K)
    (sigma : carry (columnSum v K) (K-1)=1)
    (image : SevenImageOfGrowingZeroAt t K v) :
    GrowingFiveNineTenNineAt (columnSum v K) K ∧
    SevenImageOfGrowingZeroAt t K v ∧
    ∃ u : Nat → Nat,
      Canonical (orbit 196 (t-5)) u K ∧
      SameIncomingDigits u v K K ∧
      carry (columnSum u K) K=0 ∧ columnSum u K 0=7 ∧
      carry (columnSum u K) 1=0 ∧ carry (columnSum u K) 2=0 ∧
      carry (columnSum u K) (K-1)=0 ∧
      v 0=7 ∧ v (K-1)=7 ∧
      columnSum u K 1=2+4*carry (columnSum v K) (K-1) ∧
      carry (columnSum u K) (K-2)=carry (columnSum v K) (K-1) ∧
      columnSum u K 2=13+4*carry (columnSum v K) (K-2) ∧
      carry (columnSum u K) 3=1 ∧
      carry (columnSum u K) (K-3)=carry (columnSum v K) (K-2) ∧
      ¬ (∀ j, j<K → columnSum u K j≤9) := by
  have oldPorts := ports
  have oldImage := image
  obtain ⟨_head,_first,_sigmaBit,tauBit,_upsilonBit,
    _second,_secondOutlet,third,_thirdOutlet,_fourth,_fourthOutlet⟩ := ports
  obtain ⟨u,canonical,edge,flat,head,lowOne,lowTwo,farZero,
    units,leading,second,secondHigh⟩ := image
  have admissible := NormalizationBridge.canonical_admissible
    (orbit 196 (t-5)) u K canonical
  have cell :=
    (folded_emission_no_overflow (columnSum u K) K 2 (by omega)
      admissible.2.2.2.1 flat).symm.trans (edge.columns 2 (by omega))
  rw [show K-1-2=K-3 by omega,lowTwo,Nat.add_zero,third] at cell
  have high := (folded_carry_transition (columnSum u K) K 2
    (by omega) admissible.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,secondHigh,sigma] at high
  have bounded := admissible.2.2.1 2 (by omega)
  have reflectedBit := carry_bounded (columnSum u K) K
    admissible.2.2.1 (K-3) (by omega)
  have value : columnSum u K 2=13+4*carry (columnSum v K) (K-2) := by
    omega
  have reflected :
      carry (columnSum u K) (K-3)=carry (columnSum v K) (K-2) := by
    omega
  have nextLow : carry (columnSum u K) 3=1 := by
    change (columnSum u K 2+carry (columnSum u K) 2)/10=1
    rw [lowTwo,Nat.add_zero]
    omega
  have notSmall : ¬ (∀ j, j<K → columnSum u K j≤9) := by
    intro small
    have atTwo := small 2 (by omega)
    omega
  exact ⟨oldPorts,oldImage,u,canonical,edge,flat,head,lowOne,lowTwo,
    farZero,units,leading,second,secondHigh,value,nextLow,reflected,notSmall⟩


/- A single fixed physical control, parameter n=9. No family occurrence
or equality to an actual196 row is asserted by these definitions. -/
def controlU (i : Nat) : Nat :=
  if i=0 ∨ i=80 then 7 else if i=1 ∨ i=79 then 6
  else if i=40 then 8 else if i%4=0 then 3
  else if i%4=2 then 13 else 1

def controlV (i : Nat) : Nat :=
  if i=0 ∨ i=80 then 14 else if i=1 ∨ i=79 then 13
  else if i=40 then 16 else if i%2=0 then 6 else 3

def controlW (i : Nat) : Nat :=
  if i=0 ∨ i=81 then 5 else if i=1 ∨ i=80 then 9
  else if i=2 ∨ i=79 ∨ i=40 ∨ i=41 then 10 else 9

def controlG (i : Nat) : Nat :=
  if i=0 ∨ i=81 then 11 else if i=1 ∨ i=80 then 9
  else if i=2 ∨ i=79 then 1 else if i=40 ∨ i=41 then 2 else 0

def controlE (i : Nat) : Nat :=
  if i=0 ∨ i=82 then 2 else if i=1 ∨ i=81 then 1
  else if i=2 ∨ i=80 then 11 else if i=3 ∨ i=79 then 1
  else if i=40 ∨ i=42 then 2 else if i=41 then 4 else 0

def controlD (i : Nat) : Nat :=
  if i=0 ∨ i=82 then 4 else if i=1 ∨ i=81 then 3
  else if i=2 ∨ i=80 then 2 else if i=3 ∨ i=79 then 3
  else if i=40 ∨ i=42 then 4 else if i=41 then 8 else 0

def controlDigits (i : Nat) : Nat :=
  if i≤40 then controlU i/2 else controlU i-controlU i/2

def controlSeed : Nat := value controlDigits 81

/-- Closed finite-domain data for the one fixed source. The unbounded
canonical conclusion below is obtained by supplying each bounded index. -/
theorem control_source_checks :
    (∀ i : Fin 81, controlDigits i.val≤9) ∧
    0<controlDigits 80 ∧
    (∀ i : Fin 81, columnSum controlDigits 81 i.val=controlU i.val) := by
  decide +kernel

theorem control_canonical :
    Canonical controlSeed controlDigits 81 ∧
    (∀ i, i<81 → columnSum controlDigits 81 i=controlU i) := by
  have checked := control_source_checks
  refine ⟨⟨by decide,?_,checked.2.1,rfl⟩,?_⟩
  · intro i hi
    exact checked.1 ⟨i,hi⟩
  · intro i hi
    exact checked.2.2 ⟨i,hi⟩

/-- All five original physical maps are checked at their own target
widths. No independent carry assignment is an input to this theorem. -/
theorem control_five_maps :
    (∀ i : Fin 81, nextColumns controlU 81 i.val=controlV i.val) ∧
    (∀ i : Fin 82, nextColumns controlV 81 i.val=controlW i.val) ∧
    (∀ i : Fin 82, nextColumns controlW 82 i.val=controlG i.val) ∧
    (∀ i : Fin 83, nextColumns controlG 82 i.val=controlE i.val) ∧
    (∀ i : Fin 83, nextColumns controlE 83 i.val=controlD i.val) := by
  decide +kernel

theorem control_carry_clock :
    carry controlU 81=0 ∧ carry controlV 81=1 ∧
    carry controlW 82=0 ∧ carry controlG 82=1 ∧
    carry controlE 83=0 ∧ carry controlD 83=0 := by
  decide +kernel

theorem control_true_centers :
    controlU 40=8 ∧ controlV 40=16 ∧
    controlW 40=10 ∧ controlW 41=10 ∧
    controlG 40=2 ∧ controlG 41=2 ∧
    controlE 41=4 ∧ controlD 41=8 := by
  decide

theorem control_full_guard_data :
    (∀ i : Fin 82, controlG i.val=controlG (82-1-i.val)) ∧
    carry (nextColumns controlG 82) 83=0 ∧
    (∀ i : Fin 83,
      nextColumns (nextColumns controlG 82) 83 i.val=controlD i.val ∧
      controlD i.val≤9) := by
  decide +kernel

/-- The full original SourceGuard, including both ends and the true
center, follows through the already existing criterion. -/
theorem control_full_guard :
    SourceGuard controlG 82 ∧ ¬ (∀ i, i<81 → controlU i≤9) := by
  have checked := control_full_guard_data
  have growing := control_carry_clock.2.2.2.1
  have symmetry : ∀ i, i<82 → controlG i=controlG (82-1-i) := by
    intro i hi
    exact checked.1 ⟨i,hi⟩
  have small :
      ∀ i, i<83 → nextColumns (nextColumns controlG 82) 83 i≤9 := by
    intro i hi
    have point := checked.2.2 ⟨i,hi⟩
    omega
  refine ⟨(hundred_small_iff_sourceGuard controlG 82
    (by decide) symmetry growing checked.2.1).mp small,?_⟩
  intro allSmall
  have atTwo := allSmall 2 (by decide)
  change 13≤9 at atTwo
  omega

def controlWidth (k : Nat) : Nat :=
  if k≤1 then 81 else if k≤3 then 82 else 83

def controlRow (k i : Nat) : Nat :=
  if k=0 then controlU i else if k=1 then controlV i
  else if k=2 then controlW i else if k=3 then controlG i
  else if k=4 then controlE i else controlD i

/-- Exact bounded iteration of the original pair update at six fixed
rows. No equality of arbitrary function tails is asserted. -/
theorem control_iteration_data :
    (∀ k : Fin 6,
      (OverflowCarryNormalization.iterPairs controlU 81 k.val).1=
        controlWidth k.val) ∧
    (∀ k : Fin 6, ∀ i : Fin 83, i.val<controlWidth k.val →
      (OverflowCarryNormalization.iterPairs controlU 81 k.val).2 i.val=
        controlRow k.val i.val) := by
  decide +kernel

/-- The full physical chain has a canonical decimal realization at
every row of this local window. Its seed remains controlSeed, not196. -/
theorem control_iterated_rows (k : Fin 6) :
    ∃ d, Canonical (orbit controlSeed k.val) d (controlWidth k.val) ∧
      ∀ i, i<controlWidth k.val →
        columnSum d (controlWidth k.val) i=controlRow k.val i := by
  obtain ⟨d,canonical,columns⟩ :=
    OverflowCarryNormalization.iterPairs_representation
      controlSeed controlDigits controlU 81 k.val
      control_canonical.1 control_canonical.2
  have width := control_iteration_data.1 k
  refine ⟨d,?_,?_⟩
  · simpa only [width] using canonical
  · intro i hi
    have bound : i<83 := by
      unfold controlWidth at hi
      split at hi
      all_goals try omega
      all_goals try split at hi
      all_goals omega
    have physical := columns i (by omega)
    rw [width] at physical
    have expected := control_iteration_data.2 k ⟨i,bound⟩ hi
    exact physical.trans expected

/-- This is a local six-step window for controlSeed, not the orbit of196.
No assertion about any earlier global first-hit history is included. -/
theorem control_first_palindrome :
    (∀ k : Fin 6, ¬ Palindrome (orbit controlSeed k.val)) ∧
    Palindrome (orbit controlSeed 6) := by
  decide +kernel

/- The bookkeeping below derives the proposed parameter filters from
the actual four-cell block, without asserting a new physical family. -/
def interiorBlocks : Nat → List Nat
  | 0 => []
  | n+1 => 3::1::13::1::interiorBlocks n

def signedAlternating : List Nat → Int
  | [] => 0
  | a::s => (a : Int)-signedAlternating s

private theorem interior_block_totals (n : Nat) :
    (interiorBlocks n).sum=18*n ∧
    signedAlternating (interiorBlocks n)=14*(n : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [interiorBlocks,List.sum_cons,signedAlternating]
    constructor <;> omega

/-- Mirroring this half and inserting the true center8 gives digit mass
half.sum+4 and signed digit sum signedAlternating(half)+4. -/
theorem half_block_totals (n : Nat) :
    (7::6::13::1::interiorBlocks n).sum+4=31+18*n ∧
    signedAlternating (7::6::13::1::interiorBlocks n)+4=
      14*(n : Int)+17 := by
  have block := interior_block_totals n
  simp only [List.sum_cons,signedAlternating]
  constructor <;> omega

theorem parameter_residue_filters (n : Nat) :
    (31+18*n)%9=4 ∧
    ((14*n+17)%11=0 ↔ n%11=9) := by
  constructor <;> omega

theorem control_mass_checks :
    DecimalMass.wordSum controlU 81=386 ∧
    DecimalMass.wordSum
      (fun i => controlU i*(if i%2=0 then 1 else 10)) 81=836 := by
  decide +kernel

private theorem value_mod_eleven (q : Nat → Nat) (L : Nat) :
    value q L%11=
      DecimalMass.wordSum (fun i => q i*(if i%2=0 then 1 else 10)) L%11 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    have power := congrArg (fun x : Nat => x%11) (AstraModular.ten_pow_mod99 L)
    rw [Nat.mod_mod_of_dvd _ (by decide : 11∣99)] at power
    simp only [value,DecimalMass.wordSum,Nat.add_mod,Nat.mul_mod,ih,power]

/-- Every canonical realization of this fixed full word has these
residues; they are not properties of only one digit representative. -/
theorem control_realization_residues
    (n : Nat) (d : Nat → Nat) (canonical : Canonical n d 81)
    (columns : ∀ i, i<81 → columnSum d 81 i=controlU i) :
    DecimalMass.digitSum n=193 ∧ n%11=0 := by
  have sums := control_mass_checks
  have same := DecimalMass.wordSum_congr (columnSum d 81) controlU 81 columns
  rw [DecimalMass.wordSum_columns,sums.1] at same
  have mass := DecimalMass.digitSum_value d 81 canonical.2.1
  rw [canonical.2.2.2] at mass
  have numeric := step_eq_word_value n d controlU 81 canonical columns
  have residue := AstraModular.step_mod_of_dvd99 11 n d 81 (by decide) canonical
  have wordValue := value_mod_eleven controlU 81
  rw [sums.2] at wordValue
  rw [if_neg (by decide : ¬ 81%2=0),numeric,wordValue] at residue
  constructor <;> omega

/-- A necessary clock filter under an explicitly supplied actual-row
equality. The theorem does not establish that equality or an occurrence. -/
theorem control_actual_clock_filter
    (t : Nat) (d : Nat → Nat) (time : 110≤t)
    (canonical : Canonical (orbit 196 (t-5)) d 81)
    (columns : ∀ i, i<81 → columnSum d 81 i=controlU i) :
    t%6=3 := by
  have residues := control_realization_residues
    (orbit 196 (t-5)) d canonical columns
  have phase := P196.Direct196Overflow.Population.orbit_mass_phase (t-5)
  rw [residues.1] at phase
  simp only [P196.Direct196Overflow.Population.phase] at phase
  split at phase
  all_goals try omega
  all_goals try split at phase
  all_goals try omega
  all_goals try split at phase
  all_goals try omega
  all_goals try split at phase
  all_goals try omega

theorem control_parameter_and_clock :
    9%11=9 ∧ 31+18*9=193 ∧ 14*9+17=143 ∧
    47≤81 ∧ 110≤147 ∧ 147%6=3 ∧
    81≤47+(147-5-100) := by
  decide

#print axioms same_sigma_one_image_third

#print axioms control_canonical
#print axioms control_five_maps
#print axioms control_carry_clock
#print axioms control_true_centers
#print axioms control_full_guard
#print axioms control_first_palindrome
#print axioms half_block_totals
#print axioms parameter_residue_filters
#print axioms control_realization_residues
#print axioms control_actual_clock_filter
#print axioms control_parameter_and_clock

#print axioms control_iteration_data
#print axioms control_iterated_rows

end Direct196Nongrowth.TwoEntry1191ZeroSigmaOneObstruction
