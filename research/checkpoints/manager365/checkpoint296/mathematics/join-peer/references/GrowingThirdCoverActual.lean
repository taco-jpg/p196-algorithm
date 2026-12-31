import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
import P196.Direct196Nongrowth.TwoEntryGrowingThirdCover

/-!
SOURCE_ONLY_UNCOMPILED. Pointwise additive attachment to unchanged63f18.
The complete old predicate is first. Its existing actual w/W is destructured
once and returned with every old canonical, step, map, survivor, membership,
output-digit, and growing-context field. FourthGuardData and the start at3
supply the local premises; no new Original7 caller premise is introduced.
-/
namespace Direct196Nongrowth.TwoEntryGrowingThirdCoverActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryGrowingThirdCover

set_option autoImplicit false
set_option Elab.async false

theorem retain_same_actual_third_cover
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualGrowingCoupledPredecessor t P d p g ∧
    Next349FourthData P P (columnSum d P) p g ∧
    NineBandAt P g 3 ∧
    ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
      step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
      SameIncomingDigits w d W P ∧
      Surviving349 (columnSum w W) W P ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
      Output349Digits d P ∧
      SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
      ((((columnSum w W 3 = 1 ∨ columnSum w W 3 = 10) ∧
          columnSum d P 3 = 9) ∨
        ((columnSum w W 3 = 6 ∨ columnSum w W 3 = 15) ∧
          columnSum d P 3 = 14) ∨
        (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17))) := by
  refine ⟨old, fourth, start, ?_⟩
  rcases old with
    ⟨_ancestry, _old, w, W, hw, stepw, map, surviving, membership, digits, coupled⟩
  obtain ⟨e, K, he, lower, _upper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 5)
  have sameWidth : K = W :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique he hw).1
  have width29 : 29 ≤ W := by omega
  have width4 : 4 ≤ W := Nat.le_trans (by decide : 4 ≤ 29) width29
  have q0 : columnSum w W 0 = 12 := surviving.2.2.2.1
  have q1 : columnSum w W 1 = 1 := surviving.2.2.2.2.2.1
  have q2 : columnSum w W 2 = 17 := surviving.2.2.2.2.2.2.2.2.1
  have oldThird : Third349CarryCases P P (columnSum d P) p g := fourth.2.1
  have g3 : g 3 = 9 := start.1
  have covered := same_third_cover W P (columnSum w W) (columnSum d P) p g
    coupled width4 q0 q1 q2 oldThird g3
  exact ⟨w, W, hw, stepw, map, surviving, membership, digits, coupled, covered⟩

#print axioms retain_same_actual_third_cover
end Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
