import P196.Direct196Overflow.AZeroFirstHighHeadEightRoute
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Direct196Overflow.MaskPopulation

/-!
SOURCE_ONLY_UNCOMPILED.
One fixed physical model of the mixed P -> H -> G -> F -> E -> D corridor.
The center carry is one, despite all genuine maps, admissibility, first-high
prior-small data, the complete original center interface and the neutral route.

This is not an actual196 orbit witness. The original seed identity, the
earlier absolute first-hit history and the late clock/width premises are
not supplied. Only the first palindrome of this seven-row window is proved.
The exact phase residues and divisibility by eleven do not establish a clock.
No model family, width search, older-row extension or native execution occurs.
The imported original-seven-input endpoints remain unchanged.
-/
namespace Direct196Overflow.AZeroMixedCenterPhysicalModel

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Overflow.AZeroZeroResetSuffix
open Direct196Overflow.AZeroZeroResetHighCenter
open Direct196Overflow.AZeroUniformFirstHigh
open Direct196Overflow.AZeroFirstHighCenterBoundary
open Direct196Overflow.AZeroFirstHighHPredecessor
open Direct196Overflow.AZeroFirstHighHeadEightRoute
open N152CarrySeparation.NeutralRunInverse
open X07AdaptiveZeros.RegularInverseLanguage

set_option autoImplicit false
set_option Elab.async false

def exampleValue (j : Nat) : Nat :=
  match j with
  | 0 => 4255555592394832944444424
  | 1 => 8500000084779765899999948
  | 2 => 17000000070459540700000006
  | 3 => 77000000775054947700000077
  | 4 => 154000001550000005400000154
  | 5 => 605000006050000060500000605
  | 6 => 1111000011110000111100001111
  | _ => 0

def exampleWidth (j : Nat) : Nat :=
  if j≤1 then 25 else if j≤3 then 26 else if j≤5 then 27 else 28

def exampleDigits (j i : Nat) : Nat :=
  (exampleValue j / 10^i)%10

def exampleColumns (j : Nat) : Nat → Nat :=
  columnSum (exampleDigits j) (exampleWidth j)

/-- Canonical digit maps and first-hit timing are local to this exact window. -/
def PhysicalWindow (v W : Nat → Nat) (a : Nat → Nat → Nat) : Prop :=
  (∀ j, j≤6 → Canonical (v j) (a j) (W j)) ∧
  (∀ j, j≤6 → Admissible (W j) (columnSum (a j) (W j))) ∧
  (∀ j, j<6 → step (v j)=v (j+1)) ∧
  (∀ j, j<6 → SameIncomingDigits (a j) (a (j+1)) (W j) (W (j+1))) ∧
  (∀ j, j<6 → ¬ Palindrome (v j)) ∧ Palindrome (v 6) ∧
  (∀ j, j≤6 →
    DecimalMass.digitSum (v j)%9=P196.Direct196Overflow.Population.phase j ∧
    v j%11=0)

/-- Exactly the map, prefix and carry clauses of SelectedResetHistory.
Its two Canonical(orbit196 ...) clauses are deliberately not asserted. -/
def ResetPhysicalHistory (N m : Nat) (h g f : Nat → Nat) : Prop :=
  carry g N=0 ∧
  wordPrefix g (m+3)=[7,7]++List.replicate (m+1) 0 ∧
  carry h (N-1)=1 ∧
  wordPrefix h (m+3)=[16]++List.replicate (m+2) 9 ∧
  (∀ i, i<N → nextColumns g N i=f i) ∧
  (∀ i, i<N → nextColumns h (N-1) i=g i) ∧
  g (m+3)=7 ∧ g (m+4)=7 ∧
  carry g (m+3)=0 ∧ carry g (m+4)=0 ∧ carry g (m+5)=0 ∧
  carry g (N-(m+3))=0 ∧
  carry g (N-1-(m+3))=0 ∧ carry g (N-1-(m+4))=0 ∧
  h (m+2)=9 ∧ carry h (m+3)=1

/-- No conclusion about the P center carry is assumed here. -/
def MixedPhysicalFrontier (N m k : Nat)
    (p h g f e d : Nat → Nat) : Prop :=
  4≤m ∧ m+6≤k ∧
  Admissible (N-1) p ∧ carry p (N-1)=0 ∧
  (∀ i, i<N-1 → nextColumns p (N-1) i=h i) ∧
  Accepts (N-1) p (actualState (N-1) p) ∧
  Terminal (actualState (N-1) p ((N-1)/2)) (inputCenter (N-1) p) ∧
  ResetPhysicalHistory N m h g f ∧
  SuffixOutcome N (m+5) h g f e d ∧
  FirstHighPostAt N (m+6) h g f e d ∧
  FirstHighEvenCenterAt N k h g f e d ∧
  HeadEightRouteAt N m p

/-- This proposition remains unsupplied. It restores the omitted seed link
and all first-hit history before the beginning of the fixed window. -/
def Original196Completion (clock : Nat) : Prop :=
  exampleValue 0=orbit 196 clock ∧
  ∀ u, u<clock → ¬ Palindrome (orbit 196 u)

theorem example_canonical (j : Nat) (hj : j≤6) :
    Canonical (exampleValue j) (exampleDigits j) (exampleWidth j) := by
  have hb (i : Nat) : exampleDigits j i≤9 := by
    dsimp only [exampleDigits]
    have hm := Nat.mod_lt (exampleValue j / 10^i) (by decide : 0<10)
    omega
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide, fun i _ => hb i, by decide, by decide⟩

theorem example_admissible (j : Nat) (hj : j≤6) :
    Admissible (exampleWidth j) (exampleColumns j) := by
  exact NormalizationBridge.canonical_admissible
    (exampleValue j) (exampleDigits j) (exampleWidth j)
    (example_canonical j hj)

theorem example_steps (j : Nat) (hj : j<6) :
    step (exampleValue j)=exampleValue (j+1) := by
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_incoming (j : Nat) (hj : j<6) :
    SameIncomingDigits (exampleDigits j) (exampleDigits (j+1))
      (exampleWidth j) (exampleWidth (j+1)) := by
  exact canonical_step_digits (exampleValue j) (exampleValue (j+1))
    (exampleWidth j) (exampleWidth (j+1))
    (exampleDigits j) (exampleDigits (j+1))
    (example_canonical j (by omega)) (example_canonical (j+1) (by omega))
    (example_steps j hj)

theorem example_first_palindrome :
    (∀ j, j<6 → ¬ Palindrome (exampleValue j)) ∧
      Palindrome (exampleValue 6) := by
  refine ⟨?_, by decide⟩
  intro j hj
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_phase_and_eleven (j : Nat) (hj : j≤6) :
    DecimalMass.digitSum (exampleValue j)%9=
      P196.Direct196Overflow.Population.phase j ∧ exampleValue j%11=0 := by
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem example_physical_window :
    PhysicalWindow exampleValue exampleWidth exampleDigits := by
  exact ⟨example_canonical,example_admissible,example_steps,example_incoming,
    example_first_palindrome.1,example_first_palindrome.2,
    example_phase_and_eleven⟩

theorem example_accepts (j : Nat) (hj : j≤5) :
    Accepts (exampleWidth j) (exampleColumns j)
      (actualState (exampleWidth j) (exampleColumns j)) :=
  actual_accepts _ _ (example_admissible j (by omega))

theorem example_terminal (j : Nat) (hj : j≤5) :
    Terminal (actualState (exampleWidth j) (exampleColumns j) (exampleWidth j/2))
      (inputCenter (exampleWidth j) (exampleColumns j)) :=
  actual_terminal _ _ (example_admissible j (by omega))

theorem example_physical_suffix :
    PhysicalSuffix 26 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  refine {
    hAd := example_admissible 1 (by decide)
    gAd := example_admissible 2 (by decide)
    fAd := example_admissible 3 (by decide)
    eAd := example_admissible 4 (by decide)
    hEnd := by decide
    gEnd := by decide
    fEnd := by decide
    eEnd := by decide
    hMap := (example_incoming 1 (by decide)).columns
    gMap := (example_incoming 2 (by decide)).columns
    fMap := (example_incoming 3 (by decide)).columns
    eMap := (example_incoming 4 (by decide)).columns
    binary := ?_ }
  have hb : ∀ i : Fin 27, exampleColumns 5 i=0 ∨ exampleColumns 5 i=11 := by decide
  intro i hi
  exact hb ⟨i,hi⟩

theorem example_reset_history :
    ResetPhysicalHistory 26 5 (exampleColumns 1)
      (exampleColumns 2) (exampleColumns 3) := by
  refine ⟨by decide,by decide,by decide,by decide,
    (example_incoming 2 (by decide)).columns,
    (example_incoming 1 (by decide)).columns,?_⟩
  decide

theorem example_four_centers :
    FourCenters 26 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) := by
  exact ⟨example_terminal 1 (by decide),example_terminal 2 (by decide),
    example_terminal 3 (by decide),example_terminal 4 (by decide)⟩

theorem example_even_center :
    FirstHighEvenCenterAt 26 12 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  refine ⟨by decide,example_four_centers,?_⟩
  decide

theorem example_high_successor :
    HighSuccessor 26 13 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  refine ⟨example_four_centers,Or.inl ?_⟩
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    Or.inl (by decide)⟩

theorem example_prior_small (i : Nat) (hi : i<12) :
    exampleColumns 2 i≤9 := by
  have hb : ∀ i : Fin 12, exampleColumns 2 i≤9 := by decide
  exact hb ⟨i,hi⟩

theorem example_nine_segment (i : Nat) (lo : 11≤i) (hi : i<12) :
    exampleColumns 2 i=9 ∧
    NineTail (actualState 26 (exampleColumns 2) i)
      (actualState 26 (exampleColumns 3) i)
      (actualState 27 (exampleColumns 4) i) ∧
    Balance (actualState 25 (exampleColumns 1) i) (nineBalance (i-11)) := by
  have he : i=11 := by omega
  subst i
  decide

theorem example_nine_block :
    NineBlock 26 11 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  exact ⟨12,by decide,by decide,by decide,example_nine_segment,
    by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem example_suffix_outcome :
    SuffixOutcome 26 10 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  refine ⟨example_physical_suffix,by decide,
    example_accepts 1 (by decide),example_accepts 2 (by decide),
    example_accepts 3 (by decide),example_accepts 4 (by decide),
    by decide,by decide,by decide,by decide,
    Or.inr ⟨by decide,by decide,by decide,example_nine_block⟩,?_⟩
  intro i hi high
  exact actual_high_tail_inputs 26 i (exampleColumns 1) (exampleColumns 2)
    (exampleColumns 3) (exampleColumns 4) (exampleColumns 5)
    example_physical_suffix hi high

theorem example_first_high :
    FirstHighAt 26 11 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  exact ⟨11,12,by decide,by decide,by decide,by decide,
    example_prior_small,example_nine_segment,
    by decide,by decide,by decide,by decide,by decide,by decide,
    example_high_successor⟩

theorem example_post :
    FirstHighPostAt 26 11 (exampleColumns 1) (exampleColumns 2)
      (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  refine ⟨example_physical_suffix,example_first_high,
    11,12,by decide,by decide,by decide,by decide,
    example_prior_small,example_nine_segment,
    by decide,by decide,by decide,by decide,by decide,by decide,
    example_high_successor,by decide,by decide,?_⟩
  intro _
  exact example_even_center

theorem example_head_eight_route :
    HeadEightRouteAt 26 5 (exampleColumns 0) := by
  have hnine : ∀ j, j<7 →
      nextColumns (exampleColumns 0) 25 (j+1)=9 := by
    have hb : ∀ j : Fin 7, nextColumns (exampleColumns 0) 25 (j.val+1)=9 := by decide
    intro j hj
    exact hb ⟨j,hj⟩
  obtain ⟨ending,outer,second,route⟩ :=
    Direct196Overflow.AZeroEarlierRoute.sixteen_nine_run_source
      (exampleColumns 0) 25 6 (example_admissible 0 (by decide))
      (by decide) (by decide) hnine
  obtain ⟨_ending,_outer,_second,low,high⟩ :=
    Direct196Overflow.AZeroEarlierRoute.sixteen_nine_boundary
      (exampleColumns 0) 25 (example_admissible 0 (by decide))
      (by decide) (by decide) (hnine 0 (by decide))
  have third := Direct196Overflow.AZeroTripleHistory.neutral_first_coefficient
    (exampleColumns 0) 5
    (state (carry (exampleColumns 0) 8) (carry (exampleColumns 0) 17)) route
  exact ⟨ending,outer,second,low,high,route,third,
    route_phase route (by decide),route_mass route (by decide)⟩

theorem example_h_center_previous :
    HCenterPreviousAt 26 12 (exampleColumns 0) (exampleColumns 1) := by
  refine ⟨by decide,example_admissible 0 (by decide),by decide,
    (example_incoming 0 (by decide)).columns,
    example_accepts 0 (by decide),example_terminal 0 (by decide),?_⟩
  decide

theorem example_center_gap :
    HeadEightCenterGapAt 26 5 12 (exampleColumns 0) (exampleColumns 1) := by
  refine ⟨example_h_center_previous,by decide,by decide,?_,Or.inl (by decide)⟩
  intro allNine
  have alleged := allNine 8 (by decide) (by decide)
  have actual : exampleColumns 1 8=16 := by decide
  omega

theorem example_mixed_frontier :
    MixedPhysicalFrontier 26 5 12 (exampleColumns 0) (exampleColumns 1)
      (exampleColumns 2) (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) := by
  exact ⟨by decide,by decide,example_admissible 0 (by decide),by decide,
    (example_incoming 0 (by decide)).columns,
    example_accepts 0 (by decide),example_terminal 0 (by decide),
    example_reset_history,example_suffix_outcome,example_post,
    example_even_center,example_head_eight_route⟩

theorem example_entry_prefixes :
    2*5+13≤27 ∧ carry (exampleColumns 5) 27=1 ∧
    wordPrefix (exampleColumns 5) 10=[11,0,11,0,0,0,0,0,11,0] ∧
    wordPrefix (exampleColumns 4) 10=[5,10,5,0,0,0,0,0,5,10] ∧
    wordPrefix (exampleColumns 3) 10=[14,14,0,0,0,0,0,0,14,14] := by
  decide

theorem exact_physical_obstruction :
    PhysicalWindow exampleValue exampleWidth exampleDigits ∧
    MixedPhysicalFrontier 26 5 12 (exampleColumns 0) (exampleColumns 1)
      (exampleColumns 2) (exampleColumns 3) (exampleColumns 4) (exampleColumns 5) ∧
    HeadEightCenterGapAt 26 5 12 (exampleColumns 0) (exampleColumns 1) ∧
    carry (exampleColumns 0) 12=1 ∧ exampleColumns 0 12=8 := by
  exact ⟨example_physical_window,example_mixed_frontier,
    example_center_gap,by decide,by decide⟩

theorem physical_carry_zero_not_forced :
    ¬ (∀ (N m k : Nat) (p h g f e d : Nat → Nat),
      MixedPhysicalFrontier N m k p h g f e d → carry p k=0) := by
  intro forced
  have zero := forced 26 5 12 (exampleColumns 0) (exampleColumns 1)
    (exampleColumns 2) (exampleColumns 3) (exampleColumns 4) (exampleColumns 5)
    example_mixed_frontier
  have one : carry (exampleColumns 0) 12=1 := by decide
  omega

/-- A late clock is not licensed by the matching residue labels.
This fixed model does not satisfy this late-clock/width conjunction. -/
theorem example_late_clock_width_obstruction (clock : Nat) (late : 99≤clock) :
    ¬ (clock+11≤4*exampleWidth 0) := by
  change ¬ (clock+11≤100)
  omega

end Direct196Overflow.AZeroMixedCenterPhysicalModel
