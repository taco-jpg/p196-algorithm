import P196.Direct196Nongrowth.TwoEntryGrowingThirdCoverActual

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
set_option autoImplicit false
set_option Elab.async false

example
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
        (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17))) :=
  retain_same_actual_third_cover t P d p g ht old fourth start

#print axioms retain_same_actual_third_cover
