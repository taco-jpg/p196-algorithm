import P196.Actual196SourceNineE8ConstrainedEighthExclusions
import P196.Actual196C2BOneHNineEighthFailedRoute

/-!
Five SAME-parent eight-column roots have finite predecessor trees.
The30 saved rows have25 edges and maximum rank3. Eleven exact inverse
rows reuse the earlier saved-row certificate; only19 inverse equalities
are new decisions here. Every row breaks
width-eight outer reflection. Both predecessor modes and their terminal
carry checks use the accepted prefixPredecessors definition unchanged.
The accepted EightAncestorDead soundness theorem is reused with zero
framework novelty. The other three parent bit patterns remain open.
No additional age premise or whole H9 exclusion is asserted.
-/
namespace Actual196C2BOneHNineZeroReturnParentEight

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8ConstrainedEighthExclusions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def excludedZeroReturnParentRoots : List (List Nat) :=
  [[9,14,2,5,4,5,9,11],[9,14,2,5,13,5,9,11],[9,14,2,14,4,5,9,11],[9,14,2,14,13,5,9,11],[9,14,11,14,4,5,9,11]]

private theorem dead000 : EightAncestorDead [1,4,5,2,17,17,5,6] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,2,17,17,5,6] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead001 : EightAncestorDead [1,4,5,2,17,17,6,11] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,2,17,17,6,11] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead002 : EightAncestorDead [1,4,5,4,0,8,3,6] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,4,0,8,3,6] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead003 : EightAncestorDead [1,4,5,4,1,10,11,18] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,4,1,10,11,18] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead004 : EightAncestorDead [1,4,5,4,1,10,13,3] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,5,4,1,10,13,3] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead005 : EightAncestorDead [1,4,6,6,10,5,2,3] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,6,10,5,2,3] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead006 : EightAncestorDead [1,4,6,6,10,5,3,8] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,6,10,5,3,8] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead007 : EightAncestorDead [1,4,6,6,10,5,4,13] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [1,4,6,6,10,5,4,13] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead008 : EightAncestorDead [2,8,10,5,18,0,12,7] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,5,18,0,12,7] = [] := by
      decide +kernel
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead009 : EightAncestorDead [2,8,10,5,15,15,11,12] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,5,15,15,11,12] = [[1,4,5,2,17,17,5,6]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead000

private theorem dead010 : EightAncestorDead [2,8,10,5,15,15,14,2] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,5,15,15,14,2] = [[1,4,5,2,17,17,6,11]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead001

private theorem dead011 : EightAncestorDead [2,8,10,8,0,16,6,12] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,8,0,16,6,12] = [[1,4,5,4,0,8,3,6]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead002

private theorem dead012 : EightAncestorDead [2,8,10,8,3,1,4,17] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,8,3,1,4,17] = [[1,4,5,4,1,10,11,18]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead003

private theorem dead013 : EightAncestorDead [2,8,10,8,3,1,7,7] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,10,8,3,1,7,7] = [[1,4,5,4,1,10,13,3]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead004

private theorem dead014 : EightAncestorDead [2,8,12,13,0,11,4,7] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,13,0,11,4,7] = [[1,4,6,6,10,5,2,3]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead005

private theorem dead015 : EightAncestorDead [2,8,12,13,0,11,6,17] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,13,0,11,6,17] = [[1,4,6,6,10,5,3,8]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead006

private theorem dead016 : EightAncestorDead [2,8,12,13,0,11,9,7] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,8,12,13,0,11,9,7] = [[1,4,6,6,10,5,4,13]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead007

private theorem dead017 : EightAncestorDead [4,17,0,12,16,2,4,15] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,12,16,2,4,15] = [[2,8,10,5,18,0,12,7]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([4,17,0,12,16,2,4,15],[[2,8,10,5,18,0,12,7]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead008

private theorem dead018 : EightAncestorDead [4,17,0,12,11,12,4,5] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,12,11,12,4,5] = [[2,8,10,5,15,15,11,12]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([4,17,0,12,11,12,4,5],[[2,8,10,5,15,15,11,12]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead009

private theorem dead019 : EightAncestorDead [4,17,0,12,11,12,9,5] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,12,11,12,9,5] = [[2,8,10,5,15,15,14,2]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([4,17,0,12,11,12,9,5],[[2,8,10,5,15,15,14,2]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead010

private theorem dead020 : EightAncestorDead [4,17,0,17,1,12,14,5] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,1,12,14,5] = [[2,8,10,8,0,16,6,12]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([4,17,0,17,1,12,14,5],[[2,8,10,8,0,16,6,12]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead011

private theorem dead021 : EightAncestorDead [4,17,0,17,6,2,14,15] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,6,2,14,15] = [[2,8,10,8,3,1,7,7]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([4,17,0,17,6,2,14,15],[[2,8,10,8,3,1,7,7]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead013

private theorem dead022 : EightAncestorDead [4,17,0,17,6,2,9,15] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,0,17,6,2,9,15] = [[2,8,10,8,3,1,4,17]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([4,17,0,17,6,2,9,15],[[2,8,10,8,3,1,4,17]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead012

private theorem dead023 : EightAncestorDead [4,17,5,7,2,2,14,15] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,7,2,2,14,15] = [[2,8,12,13,0,11,6,17]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead015

private theorem dead024 : EightAncestorDead [4,17,5,7,2,2,9,15] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,17,5,7,2,2,9,15] = [[2,8,12,13,0,11,4,7],[2,8,12,13,0,11,9,7]] := by
      decide +kernel
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact dead014
    · exact dead016

private theorem dead025 : EightAncestorDead [9,14,2,5,13,5,9,11] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,5,13,5,9,11] = [[4,17,0,12,16,2,4,15]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([9,14,2,5,13,5,9,11],[[4,17,0,12,16,2,4,15]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead017

private theorem dead026 : EightAncestorDead [9,14,11,14,4,5,9,11] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,11,14,4,5,9,11] = [[4,17,5,7,2,2,9,15],[4,17,5,7,2,2,14,15]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([9,14,11,14,4,5,9,11],[[4,17,5,7,2,2,9,15],[4,17,5,7,2,2,14,15]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact dead024
    · exact dead023

private theorem dead027 : EightAncestorDead [9,14,2,14,13,5,9,11] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,14,13,5,9,11] = [[4,17,0,17,6,2,9,15],[4,17,0,17,6,2,14,15]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([9,14,2,14,13,5,9,11],[[4,17,0,17,6,2,9,15],[4,17,0,17,6,2,14,15]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact dead022
    · exact dead021

private theorem dead028 : EightAncestorDead [9,14,2,14,4,5,9,11] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,14,4,5,9,11] = [[4,17,0,17,1,12,14,5]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([9,14,2,14,4,5,9,11],[[4,17,0,17,1,12,14,5]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead020

private theorem dead029 : EightAncestorDead [9,14,2,5,4,5,9,11] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,14,2,5,4,5,9,11] = [[4,17,0,12,11,12,4,5],[4,17,0,12,11,12,9,5]] :=
      Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
        ([9,14,2,5,4,5,9,11],[[4,17,0,12,11,12,4,5],[4,17,0,12,11,12,9,5]]) (by decide +kernel)
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact dead018
    · exact dead019

theorem excluded_zero_return_parent_roots_dead
    (p : List Nat) (hp : p ∈ excludedZeroReturnParentRoots) :
    EightAncestorDead p := by
  simp only [excludedZeroReturnParentRoots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact dead029
  · exact dead025
  · exact dead028
  · exact dead027
  · exact dead026

theorem excluded_zero_return_parent_roots_actual_impossible
    (p : List Nat) (hbad : p ∈ excludedZeroReturnParentRoots)
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=p) : False :=
  eight_ancestor_dead_actual_impossible
    (excluded_zero_return_parent_roots_dead p hbad) t L d hL hd hp

theorem actual_hnine_zero_return_parent_bits
    (t L a b s : Nat) (d : Nat → Nat)
    (hL : 8≤L) (ha : a<2) (hb : b<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=
      [9,14,2+9*a,5+9*b,4+9*s,5,9,11]) :
    a=1 ∧ (b=1 → s=1) := by
  apply Classical.byContradiction
  intro hcorr
  have haCases : a=0 ∨ a=1 := by omega
  have hbCases : b=0 ∨ b=1 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have hbad : [9,14,2+9*a,5+9*b,4+9*s,5,9,11] ∈ excludedZeroReturnParentRoots := by
    rcases haCases with rfl | rfl <;>
      rcases hbCases with rfl | rfl <;>
      rcases hsCases with rfl | rfl <;>
      simp_all [excludedZeroReturnParentRoots]
  exact excluded_zero_return_parent_roots_actual_impossible _ hbad t L d hL hd hp

#print axioms excluded_zero_return_parent_roots_dead
#print axioms excluded_zero_return_parent_roots_actual_impossible
#print axioms actual_hnine_zero_return_parent_bits

end Actual196C2BOneHNineZeroReturnParentEight
