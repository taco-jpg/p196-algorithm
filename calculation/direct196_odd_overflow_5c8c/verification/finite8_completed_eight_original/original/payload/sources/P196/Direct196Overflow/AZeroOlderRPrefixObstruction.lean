import P196.Direct196Overflow.AZeroProductChoiceCompleteness
import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.AZeroTenRowCentreCounterpath

/-!
SOURCE_ONLY_UNCOMPILED.
Turn the exact empty-prefix calculations into physical impossibility
using the existing complete one-column choice list. No completeness of
the whole predecessor search or original196 membership is assumed.
-/
namespace Direct196Overflow.AZeroOlderRPrefixObstruction
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroTenRowCentreCounterpath
set_option autoImplicit false
set_option Elab.async false

/-- Every physical prefix appears in the original finite pairPaths list.
The entire final State is retained; no scalar replacement is used. -/
theorem actual_pairPaths_member
    (n : Nat) (q : Nat → Nat) (ha : Admissible n q)
    (target : List Nat) (j fuel : Nat) (left : List Nat)
    (hfit : j+fuel≤n)
    (hout : ∀ i, j≤i → i<j+fuel →
      nextColumns q n i=target.getD i 0) :
    ∃ path : List Nat,
      (path,actualState n q (j+fuel)) ∈
        pairPaths target fuel j (actualState n q j) left := by
  induction fuel generalizing j left with
  | zero =>
      refine ⟨left,?_⟩
      simp [pairPaths]
  | succ fuel ih =>
      have fits : j<n := by omega
      have transition := actual_transition_full n q ha j fits
      have emission : emit (actualState n q j) (q j)
          (actualState n q (j+1)).high=target.getD j 0 :=
        (actual_emit_full n q ha j fits).trans (hout j (by omega) (by omega))
      have choice := stepChoices_complete
        (actualState n q j) (actualState n q (j+1)) (q j)
        (target.getD j 0) transition emission
      obtain ⟨path,member⟩ := ih (j := j+1) (left := left ++ [q j])
        (by omega) (by
          intro i lower upper
          exact hout i (by omega) (by omega))
      refine ⟨path,?_⟩
      simp only [pairPaths]
      apply List.mem_flatMap.mpr
      refine ⟨(q j,actualState n q (j+1)),choice,?_⟩
      have index : j+1+fuel=j+(fuel+1) := by omega
      simpa only [index] using member

private theorem growing_three_empty :
    pairPaths [9,9,11] 3 0 (initial 1) []=[] := by
  decide

private theorem nongrowing_seventeen_empty :
    pairPaths r18 17 0 (initial 0) []=[] := by
  decide

private theorem growing_three_impossible
    (n : Nat) (q : Nat → Nat) (ha : Admissible n q)
    (hfit : 3≤n) (hg : carry q n=1)
    (h0 : nextColumns q n 0=9)
    (h1 : nextColumns q n 1=9)
    (h2 : nextColumns q n 2=11) : False := by
  have output : ∀ i, 0≤i → i<0+3 →
      nextColumns q n i=([9,9,11] : List Nat).getD i 0 := by
    intro i _lower upper
    by_cases z : i=0
    · subst i
      exact h0
    · by_cases one : i=1
      · subst i
        exact h1
      · have two : i=2 := by omega
        subst i
        exact h2
  obtain ⟨path,member⟩ := actual_pairPaths_member n q ha
    [9,9,11] 0 3 [] hfit output
  rw [actual_initial n q ha,hg,growing_three_empty] at member
  simp at member

/-- The original R prefix9,9,11 forces its own predecessor not to grow.
This is uniform in the width and uses only the first three outputs. -/
theorem prefix_nine_nine_eleven_forces_no_growth
    (n : Nat) (q : Nat → Nat) (ha : Admissible n q)
    (hfit : 3≤n)
    (h0 : nextColumns q n 0=9)
    (h1 : nextColumns q n 1=9)
    (h2 : nextColumns q n 2=11) :
    carry q n=0 := by
  have bound := carry_bounded q n ha.2.2.1 n (Nat.le_refl n)
  by_cases zero : carry q n=0
  · exact zero
  · have one : carry q n=1 := by omega
    exact False.elim (growing_three_impossible n q ha hfit one h0 h1 h2)

/-- The saved ten-map centre witness cannot be extended one more
actual normalization step to the left, in either width case. -/
theorem counterpath_R_has_no_admissible_predecessor
    (n : Nat) (q : Nat → Nat) (ha : Admissible n q)
    (hwidth : n+carry q n=r18.length)
    (hmap : ∀ i, i<r18.length → nextColumns q n i=r18.getD i 0) :
    False := by
  have width : r18.length=35 := by rfl
  have bound := carry_bounded q n ha.2.2.1 n (Nat.le_refl n)
  have fits : 17≤n := by omega
  have noGrowth : carry q n=0 :=
    prefix_nine_nine_eleven_forces_no_growth n q ha (by omega)
      (hmap 0 (by decide)) (hmap 1 (by decide)) (hmap 2 (by decide))
  obtain ⟨path,member⟩ := actual_pairPaths_member n q ha r18 0 17 []
    fits (by
      intro i _lower upper
      exact hmap i (by omega))
  rw [actual_initial n q ha,noGrowth,nongrowing_seventeen_empty] at member
  simp at member

#print axioms actual_pairPaths_member
#print axioms prefix_nine_nine_eleven_forces_no_growth
#print axioms counterpath_R_has_no_admissible_predecessor
end Direct196Overflow.AZeroOlderRPrefixObstruction
