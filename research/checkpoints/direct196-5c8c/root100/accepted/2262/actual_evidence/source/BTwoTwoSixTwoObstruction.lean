import P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction

/-!
New incoming exclusions2262 and44124 on the remaining nongrowing8949 arm.
Both SAME canonical predecessor steps retain their original widths and clocks.
The terminal actual1131 obstruction, growing-mode obstructions and full
interior nongrowing uniqueness theorem are reused directly from accepted
suppliers. The concrete four-cell witnesses below instantiate uniqueness;
they are not an actual-orbit existence claim. All later columns are arbitrary.
Research source; acceptance requires its separate complete native receipts.
-/
namespace Direct196Overflow.BTwoTwoSixTwoObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196TwoFourteenOuterOneZero
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
  (short_forward_nongrowing actual_nongrowing_four_relation)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem two_two_six_two_reference :
    NoOverflow [2,2,6,2] [1,1,3,1] 0 0 := by
  refine NoOverflow.cons (a:=1) (z:=0) (by decide) (by decide) rfl rfl ?_
  refine NoOverflow.cons (a:=1) (z:=0) (by decide) (by decide) rfl rfl ?_
  refine NoOverflow.cons (a:=3) (z:=0) (by decide) (by decide) rfl rfl ?_
  refine NoOverflow.cons (a:=1) (z:=0) (by decide) (by decide) rfl rfl ?_
  exact NoOverflow.nil _ _

private theorem four_four_twelve_four_reference :
    NoOverflow [4,4,12,4] [2,2,6,2] 0 0 := by
  refine NoOverflow.cons (a:=2) (z:=0) (by decide) (by decide) rfl rfl ?_
  refine NoOverflow.cons (a:=2) (z:=0) (by decide) (by decide) rfl rfl ?_
  refine NoOverflow.cons (a:=6) (z:=0) (by decide) (by decide) rfl rfl ?_
  refine NoOverflow.cons (a:=2) (z:=0) (by decide) (by decide) rfl rfl ?_
  exact NoOverflow.nil _ _

private theorem two_two_six_two_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,2,6,2] s 0 0) :
    s=[1,1,3,1] := by
  have interior : ∀ v,v∈([2,2,6,2]:List Nat) → 1≤v ∧ v≤17 ∧ v≠9 := by
    intro v hv
    have values : v=2 ∨ v=2 ∨ v=6 ∨ v=2 := by simpa using hv
    rcases values with rfl | rfl | rfl | rfl <;> decide
  exact interior_nongrowing_unique [2,2,6,2] s [1,1,3,1] 0 0
    interior (by decide) (by decide) h two_two_six_two_reference

private theorem four_four_twelve_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,4,12,4] s 0 0) :
    s=[2,2,6,2] := by
  have interior : ∀ v,v∈([4,4,12,4]:List Nat) → 1≤v ∧ v≤17 ∧ v≠9 := by
    intro v hv
    have values : v=4 ∨ v=4 ∨ v=12 ∨ v=4 := by simpa using hv
    rcases values with rfl | rfl | rfl | rfl <;> decide
  exact interior_nongrowing_unique [4,4,12,4] s [2,2,6,2] 0 0
    interior (by decide) (by decide) h four_four_twelve_four_reference

/-- The SAME nongrowing source is1131 and retains ownwidth>=5.
Its accepted actual obstruction is applied without a new entrance clock. -/
theorem actual_two_two_six_two_impossible
    (t L : Nat) (d : Nat → Nat) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 4=[2,2,6,2]) : False := by
  have mode : ∀ q K,Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,2,6,2] → carry q K=0 := by
    intro q K ad fit image
    exact short_forward_nongrowing 2 [2,6,2] (by decide) (by decide)
      (five_family_equal_second_small_fourth_impossible 2 6 2
        (by decide) (by decide) (by decide))
      q K ad (by change 4≤K; exact fit) image
  obtain ⟨r,R,canR,width,_next,_map,_zero,ng⟩ :=
    actual_nongrowing_four_relation t L 2 2 6 2 d room can head mode
  exact actual_five_family_one_one_three_one_impossible (t-1) R r
    (by omega) canR (two_two_six_two_nongrowing_source _ ng)

/-- Exclude only the fourth4 member of4412 through its SAME2262 ancestor.
The original growing4412 obstruction is reused at this exact fourth value. -/
theorem actual_four_four_twelve_four_impossible
    (t L : Nat) (d : Nat → Nat) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 4=[4,4,12,4]) : False := by
  have mode : ∀ q K,Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,4,12,4] → carry q K=0 := by
    intro q K ad fit image
    exact short_forward_nongrowing 4 [4,12,4] (by decide) (by decide)
      (five_family_four_four_twelve_growing_impossible 4)
      q K ad (by change 4≤K; exact fit) image
  obtain ⟨r,R,canR,width,_next,_map,_zero,ng⟩ :=
    actual_nongrowing_four_relation t L 4 4 12 4 d room can head mode
  exact actual_two_two_six_two_impossible (t-1) R r (by omega) canR
    (four_four_twelve_four_nongrowing_source _ ng)

#print axioms actual_two_two_six_two_impossible
#print axioms actual_four_four_twelve_four_impossible
end Direct196Overflow.BTwoTwoSixTwoObstruction
