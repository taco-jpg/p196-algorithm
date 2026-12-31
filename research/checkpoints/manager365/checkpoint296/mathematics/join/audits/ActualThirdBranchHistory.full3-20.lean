import P196.Direct196Nongrowth.TwoEntryActualThirdBranchHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryGrowingThirdCover
open Direct196Nongrowth.TwoEntryGrowingThirdCoverActual
open Direct196Nongrowth.TwoEntryActualOneNextContraction
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
set_option autoImplicit false
set_option Elab.async false

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualThirdBranchHistory.ActualThirdBranchHistory t P d p g ↔
    (ActualGrowingCoupledPredecessor t P d p g ∧
  Next349FourthData P P (columnSum d P) p g ∧
  NineBandAt P g 3 ∧ CoupledNineAt P (columnSum d P) p g 3 ∧
  ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
    step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
    SameIncomingDigits w d W P ∧
    Surviving349 (columnSum w W) W P ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
    Output349Digits d P ∧
    SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
    (columnSum w W 3 = 1 →
      columnSum w W 4 = 17 ∧
      carry (columnSum w W) 4 = 0 ∧
      carry (columnSum w W) 5 = 1 ∧
      carry (columnSum w W) (W - 3) = 0 ∧
      carry (columnSum w W) (W - 4) = 1 ∧
      GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
      GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
      columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
      p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9) ∧
    ((columnSum w W 3 = 1 ∧ columnSum d P 3 = 9 ∧
        columnSum w W 4 = 17 ∧
        Actual12117117Ancestry (t - 5) W w) ∨
      (columnSum w W 3 = 10 ∧ columnSum d P 3 = 9) ∨
      (columnSum w W 3 = 6 ∧ columnSum d P 3 = 14) ∨
      (columnSum w W 3 = 15 ∧ columnSum d P 3 = 14) ∨
      (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17))) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.ActualThirdBranchHistory

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualThirdBranchHistory t P d p g :=
  Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history t P d p g ht old fourth start

#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_same_actual_branch_history

example
    (t P : Nat) (d p g : Nat → Nat)
    (h : ActualThirdBranchHistory t P d p g) :
    (ActualGrowingCoupledPredecessor t P d p g ∧
    ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
      step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
      SameIncomingDigits w d W P ∧
      Surviving349 (columnSum w W) W P ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
      Output349Digits d P ∧
      SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
      (columnSum w W 3 = 1 →
        columnSum w W 4 = 17 ∧
        carry (columnSum w W) 4 = 0 ∧
        carry (columnSum w W) 5 = 1 ∧
        carry (columnSum w W) (W - 3) = 0 ∧
        carry (columnSum w W) (W - 4) = 1 ∧
        GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
        GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
        columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
        p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9)) ∧
    (ActualGrowingCoupledPredecessor t P d p g ∧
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
        (columnSum w W 3 = 18 ∧ columnSum d P 3 = 17)))) :=
  Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_both_old_results t P d p g h

#print axioms Direct196Nongrowth.TwoEntryActualThirdBranchHistory.retain_both_old_results

