import Lean
import P196.Direct196Overflow.BThreeThreeEightObstruction

/-! SOURCE_ONLY_UNCOMPILED_PENDING_621_335_338.
The actual1213(3+9j) source is excluded by its SAME nongrowing66(11+5j)
predecessor. Width3 is excluded by the odd second coefficient13; width4
is excluded by the unequal reflected second and third coefficients.
-/
namespace Direct196Overflow.BTwelveThirteenThreeFamilyObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196FourteenSourceNineReturnSlice (prefix_three)
open Actual196FourteenSourceEighteenZeroReturn
  (actual_nongrowing_four_relation mode_twelve_four)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

open Lean in
macro "twelveThirteenCell" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_cell))
open Lean in
macro "twelveThirteenInverse" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.ng_old_inverse))
open Lean in
macro "twelveThirteenWidthThree" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.actual_width_at_least_three))
open Lean in
macro "twelveThirteenPrefixFour" : term => pure (mkIdent (mkPrivateNameCore
  `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  `Direct196Overflow.BTenEighteenZeroNineReturn.prefix_three_four))

theorem actual_twelve_thirteen_three_family_impossible
    (t n j : Nat) (d : Nat → Nat) (jbit : j<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,13,3+9*j]) : False := by
  have room3 := twelveThirteenWidthThree t n d can
  have currentAd : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have d0 : columnSum d n 0=12 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=13 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=3+9*j := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have room : 5≤n := by
    by_cases wide : 5≤n
    · exact wide
    · rcases (show n=3 ∨ n=4 by omega) with n3 | n4
      · have center := currentAd.2.2.2.2 1 (by omega) (by omega)
        rw [d1] at center
        omega
      · have reflected := currentAd.2.2.2.1 1 (by omega)
        rw [show n-1-1=2 by omega,d1,d2] at reflected
        omega
  have head4 := twelveThirteenPrefixFour (columnSum d n) 12 13 (3+9*j) head
  obtain ⟨r,R,canR,_width,_next,maps,zero,_relation⟩ :=
    actual_nongrowing_four_relation t n 12 13 (3+9*j) (columnSum d n 3) d room can head4
      (mode_twelve_four 13 (3+9*j) (columnSum d n 3))
  let q := columnSum r R
  have ad : Admissible R q := canonical_admissible _ _ _ canR
  have roomR : 5≤R := by omega
  have cell0 := twelveThirteenCell q R 0 0 0 12 ad (by omega) zero rfl
    (by simpa only [Nat.sub_zero] using zero) ((maps 0 (by omega)).trans d0)
  obtain ⟨q0,far1,low1⟩ := twelveThirteenInverse _ _ _ _ _ _ cell0
    (by decide) (by decide) (by decide) (by decide)
  have cell1 := twelveThirteenCell q R 1 0 0 13 ad (by omega) zero low1 far1
    ((maps 1 (by omega)).trans d1)
  obtain ⟨q1,far2,low2⟩ := twelveThirteenInverse _ _ _ _ _ _ cell1
    (by decide) (by decide) (by decide) (by decide)
  have cell2 := twelveThirteenCell q R 2 0 1 (3+9*j) ad (by omega) zero low2 far2
    ((maps 2 (by omega)).trans d2)
  obtain ⟨q2,_far3,_low3⟩ := twelveThirteenInverse _ _ _ _ _ _ cell2
    (by omega) (by omega) (by omega) (by decide)
  rcases (show j=0 ∨ j=1 by omega) with j0 | j1
  · have source : wordPrefix q 3=[6,6,11] := by rw [prefix_three,q0,q1,q2,j0]
    exact BThreeThreeFiveObstruction.actual_six_six_eleven_impossible (t-1) R r canR source
  · have source : wordPrefix q 3=[6,6,16] := by rw [prefix_three,q0,q1,q2,j1]
    exact BThreeThreeEightObstruction.actual_six_six_sixteen_impossible (t-1) R r canR source

#print axioms Direct196Overflow.BTwelveThirteenThreeFamilyObstruction.actual_twelve_thirteen_three_family_impossible
end Direct196Overflow.BTwelveThirteenThreeFamilyObstruction
