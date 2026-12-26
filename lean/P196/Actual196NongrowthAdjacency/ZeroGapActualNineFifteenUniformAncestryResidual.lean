import P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne
import P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero

/-!
SOURCE_ONLY_NATIVE_PENDING.
The full actual canonical-row assumptions leave only the correlated
17/16/2 tail among the independently supplied 8/17, 7/16 and 2/11 choices.
This is a necessary-condition result. It neither supplies an occurrence
of that residual tail nor asserts a contradiction for it.
The central-one and central-zero actual theorems provide every exclusion;
no finite transition certificate or canonical-history proof is copied.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne
open P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Under the complete actual canonical-row and minimum-gap premises, the
seven-column tail must select 17,16,2 at its three variable positions. -/
theorem actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two
    (k : Nat) (d p : Nat → Nat) (W j : Nat)
    (hcan : Canonical (orbit 196 k) d W)
    (hrep : ∀ i, i < W → columnSum d W i = p i)
    (hgeom : W = 2*j+14) (hj : 14 ≤ j)
    (hpNine : p 1 = 9)
    (hhead : nextColumns p W 0 = 9 ∧
      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)
    (hTail : nextColumns p W j = 4 ∧
      (nextColumns p W (j+1) = 8 ∨ nextColumns p W (j+1) = 17) ∧
      (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16) ∧
      nextColumns p W (j+3) = 5 ∧
      nextColumns p W (j+4) = 9 ∧
      nextColumns p W (j+5) = 13 ∧
      (nextColumns p W (j+6) = 2 ∨ nextColumns p W (j+6) = 11)) :
    nextColumns p W (j+1) = 17 ∧
    nextColumns p W (j+2) = 16 ∧
    nextColumns p W (j+6) = 2 := by
  rcases hTail with
    ⟨hFour, hEightSeventeen, hSevenSixteen, hFive, hNine, hThirteen, hTwoEleven⟩
  rcases hTwoEleven with hTwo | hEleven
  · rcases hEightSeventeen with hEight | hSeventeen
    · exact False.elim
        (actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible
          k d p W j hcan hrep hgeom hj hpNine hhead hNines
          ⟨hFour, Or.inl ⟨hEight, hSevenSixteen⟩,
            hFive, hNine, hThirteen, hTwo⟩)
    · rcases hSevenSixteen with hSeven | hSixteen
      · exact False.elim
          (actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible
            k d p W j hcan hrep hgeom hj hpNine hhead hNines
            ⟨hFour, Or.inr ⟨hSeventeen, hSeven⟩,
              hFive, hNine, hThirteen, hTwo⟩)
      · exact ⟨hSeventeen, hSixteen, hTwo⟩
  · exact False.elim
      (actual196_nine_branch_minimum_gap_central_one_impossible
        k d p W j hcan hrep hgeom hj hpNine hhead hNines
        ⟨hFour, hEightSeventeen, hSevenSixteen,
          hFive, hNine, hThirteen, hEleven⟩)

#print axioms actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two

end P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual
