import P196.Actual196CommonHeadEighteenEightAncestorRows

/-!
A complete six-node inverse tree excludes [18,3,16,5,9,12,3,9]
at every actual time. Four exact old rows are projections of the unchanged
68-row provider; only three saved new rows are evaluated here. The first
two new rows are empty and close this tree. The third has128 predecessors
and remains open. The other three selected head18 roots are not excluded.
-/
namespace Actual196CommonHeadEighteenEightSecondRoot

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8ConstrainedEighthExclusions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem new_three_rows :    prefixPredecessors [1,2,9,12,12,8,17,4] = [] ∧
    prefixPredecessors [1,2,14,12,2,9,7,5] = [] ∧
    prefixPredecessors [1,3,5,6,6,10,8,8] = [[10,2,3,3,3,7,1,7],[10,2,3,3,3,7,1,16],[10,2,3,3,3,7,10,7],[10,2,3,3,3,7,10,16],[10,2,3,3,3,16,1,7],[10,2,3,3,3,16,1,16],[10,2,3,3,3,16,10,7],[10,2,3,3,3,16,10,16],[10,2,3,3,12,7,1,7],[10,2,3,3,12,7,1,16],[10,2,3,3,12,7,10,7],[10,2,3,3,12,7,10,16],[10,2,3,3,12,16,1,7],[10,2,3,3,12,16,1,16],[10,2,3,3,12,16,10,7],[10,2,3,3,12,16,10,16],[10,2,3,12,3,7,1,7],[10,2,3,12,3,7,1,16],[10,2,3,12,3,7,10,7],[10,2,3,12,3,7,10,16],[10,2,3,12,3,16,1,7],[10,2,3,12,3,16,1,16],[10,2,3,12,3,16,10,7],[10,2,3,12,3,16,10,16],[10,2,3,12,12,7,1,7],[10,2,3,12,12,7,1,16],[10,2,3,12,12,7,10,7],[10,2,3,12,12,7,10,16],[10,2,3,12,12,16,1,7],[10,2,3,12,12,16,1,16],[10,2,3,12,12,16,10,7],[10,2,3,12,12,16,10,16],[10,2,12,3,3,7,1,7],[10,2,12,3,3,7,1,16],[10,2,12,3,3,7,10,7],[10,2,12,3,3,7,10,16],[10,2,12,3,3,16,1,7],[10,2,12,3,3,16,1,16],[10,2,12,3,3,16,10,7],[10,2,12,3,3,16,10,16],[10,2,12,3,12,7,1,7],[10,2,12,3,12,7,1,16],[10,2,12,3,12,7,10,7],[10,2,12,3,12,7,10,16],[10,2,12,3,12,16,1,7],[10,2,12,3,12,16,1,16],[10,2,12,3,12,16,10,7],[10,2,12,3,12,16,10,16],[10,2,12,12,3,7,1,7],[10,2,12,12,3,7,1,16],[10,2,12,12,3,7,10,7],[10,2,12,12,3,7,10,16],[10,2,12,12,3,16,1,7],[10,2,12,12,3,16,1,16],[10,2,12,12,3,16,10,7],[10,2,12,12,3,16,10,16],[10,2,12,12,12,7,1,7],[10,2,12,12,12,7,1,16],[10,2,12,12,12,7,10,7],[10,2,12,12,12,7,10,16],[10,2,12,12,12,16,1,7],[10,2,12,12,12,16,1,16],[10,2,12,12,12,16,10,7],[10,2,12,12,12,16,10,16],[10,11,3,3,3,7,1,7],[10,11,3,3,3,7,1,16],[10,11,3,3,3,7,10,7],[10,11,3,3,3,7,10,16],[10,11,3,3,3,16,1,7],[10,11,3,3,3,16,1,16],[10,11,3,3,3,16,10,7],[10,11,3,3,3,16,10,16],[10,11,3,3,12,7,1,7],[10,11,3,3,12,7,1,16],[10,11,3,3,12,7,10,7],[10,11,3,3,12,7,10,16],[10,11,3,3,12,16,1,7],[10,11,3,3,12,16,1,16],[10,11,3,3,12,16,10,7],[10,11,3,3,12,16,10,16],[10,11,3,12,3,7,1,7],[10,11,3,12,3,7,1,16],[10,11,3,12,3,7,10,7],[10,11,3,12,3,7,10,16],[10,11,3,12,3,16,1,7],[10,11,3,12,3,16,1,16],[10,11,3,12,3,16,10,7],[10,11,3,12,3,16,10,16],[10,11,3,12,12,7,1,7],[10,11,3,12,12,7,1,16],[10,11,3,12,12,7,10,7],[10,11,3,12,12,7,10,16],[10,11,3,12,12,16,1,7],[10,11,3,12,12,16,1,16],[10,11,3,12,12,16,10,7],[10,11,3,12,12,16,10,16],[10,11,12,3,3,7,1,7],[10,11,12,3,3,7,1,16],[10,11,12,3,3,7,10,7],[10,11,12,3,3,7,10,16],[10,11,12,3,3,16,1,7],[10,11,12,3,3,16,1,16],[10,11,12,3,3,16,10,7],[10,11,12,3,3,16,10,16],[10,11,12,3,12,7,1,7],[10,11,12,3,12,7,1,16],[10,11,12,3,12,7,10,7],[10,11,12,3,12,7,10,16],[10,11,12,3,12,16,1,7],[10,11,12,3,12,16,1,16],[10,11,12,3,12,16,10,7],[10,11,12,3,12,16,10,16],[10,11,12,12,3,7,1,7],[10,11,12,12,3,7,1,16],[10,11,12,12,3,7,10,7],[10,11,12,12,3,7,10,16],[10,11,12,12,3,16,1,7],[10,11,12,12,3,16,1,16],[10,11,12,12,3,16,10,7],[10,11,12,12,3,16,10,16],[10,11,12,12,12,7,1,7],[10,11,12,12,12,7,1,16],[10,11,12,12,12,7,10,7],[10,11,12,12,12,7,10,16],[10,11,12,12,12,16,1,7],[10,11,12,12,12,16,1,16],[10,11,12,12,12,16,10,7],[10,11,12,12,12,16,10,16]] := by
  decide +kernel

private theorem dead000 : EightAncestorDead [1,2,9,12,12,8,17,4] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,2,9,12,12,8,17,4] = [] :=
      new_three_rows.1
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead001 : EightAncestorDead [1,2,14,12,2,9,7,5] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,2,14,12,2,9,7,5] = [] :=
      new_three_rows.2.1
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead002 : EightAncestorDead [2,5,9,5,5,18,14,10] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,5,9,5,5,18,14,10] = [[1,2,9,12,12,8,17,4],[1,2,14,12,2,9,7,5]] :=
      Actual196CommonHeadEighteenEightAncestorRows.computed_rows.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with hq0 | hq1
    · subst q
      exact dead000
    · subst q
      exact dead001

private theorem dead003 : EightAncestorDead [4,10,18,10,11,17,10,1] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,10,18,10,11,17,10,1] = [[2,5,9,5,5,18,14,10]] :=
      Actual196CommonHeadEighteenEightAncestorRows.computed_rows.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead002

private theorem dead004 : EightAncestorDead [9,1,18,2,4,16,1,4] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,1,18,2,4,16,1,4] = [[4,10,18,10,11,17,10,1]] :=
      Actual196CommonHeadEighteenEightAncestorRows.computed_rows.2.2.2.2.2.1
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead003

theorem head_eighteen_second_root_dead : EightAncestorDead [18,3,16,5,9,12,3,9] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [18,3,16,5,9,12,3,9] = [[9,1,18,2,4,16,1,4]] :=
      Actual196CommonHeadEighteenEightAncestorRows.computed_rows.2.1
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead004

theorem head_eighteen_second_root_actual_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=[18,3,16,5,9,12,3,9]) : False :=
  eight_ancestor_dead_actual_impossible head_eighteen_second_root_dead t L d hL hd hp

#print axioms Actual196CommonHeadEighteenEightSecondRoot.new_three_rows
#print axioms Actual196CommonHeadEighteenEightSecondRoot.head_eighteen_second_root_dead
#print axioms Actual196CommonHeadEighteenEightSecondRoot.head_eighteen_second_root_actual_impossible

end Actual196CommonHeadEighteenEightSecondRoot
