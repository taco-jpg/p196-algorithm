import P196.Direct196Nongrowth.TwoEntryActualAncestralReturnBalance

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
open Direct196Nongrowth.TwoEntryActualThirdBranchHistory
open Direct196Nongrowth.TwoEntryAncestralReturnBalanceCore
set_option autoImplicit false
set_option Elab.async false

open Direct196Nongrowth.TwoEntryActualAncestralReturnBalance

example (tau W : Nat) (w v u rho a : Nat → Nat) (L : Nat) :
    Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.SameAncestralWords tau W w v u rho a L ↔
    (6 ≤ W ∧ 5 ≤ L ∧ 100 ≤ tau - 4 ∧ L + 1 = W ∧
  Canonical (orbit 196 tau) w W ∧
  Canonical (orbit 196 (tau - 1)) v W ∧
  step (orbit 196 (tau - 1)) = orbit 196 tau ∧
  SameIncomingDigits v w W W ∧
  SixZeroEighteenPorts (columnSum v W) W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v W) 3) ∧
  TwelveOneSeventeenDigits w W ∧
  Canonical (orbit 196 (tau - 2)) u W ∧
  step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
  SameIncomingDigits u v W W ∧
  ThreeZeroNinePorts (columnSum u W) W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u W) 3) ∧
  SixZeroEighteenDigits v W ∧
  columnSum v W 3 = 10 ∧ carry (columnSum v W) 4 = 1 ∧
  carry (columnSum v W) (W - 4) = 0 ∧
  columnSum v W 4 = 8 ∧ carry (columnSum v W) 5 = 0 ∧
  carry (columnSum v W) (W - 5) = 0 ∧
  columnSum u W 3 = 5 ∧ carry (columnSum u W) 4 = 0 ∧
  carry (columnSum u W) (W - 4) = 0 ∧
  columnSum u W 4 = 4 ∧ carry (columnSum u W) 5 = 0 ∧
  carry (columnSum u W) (W - 5) = 0 ∧
  Canonical (orbit 196 (tau - 3)) rho W ∧
  step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) ∧
  SameIncomingDigits rho u W W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum rho W) 3) ∧
  Canonical (orbit 196 (tau - 4)) a L ∧
  step (orbit 196 (tau - 4)) = orbit 196 (tau - 3) ∧
  SameIncomingDigits a rho L W ∧
  Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
  carry (columnSum rho W) W = 0 ∧ carry (columnSum a L) L = 1 ∧
  Forced11922Ports W (columnSum rho W) ∧
  Growing1018Ports L (columnSum a L)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.SameAncestralWords

example (W : Nat) (rho u v : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.AncestralCutStart W rho u v ↔
    (WeightedCut rho u v 3 = 5 ∧
  WeightedCut rho u v 4 = 1 ∧
  WeightedCut rho u v 5 = 0 ∧
  WeightedCut rho u v (W - 3) = 1 ∧
  WeightedCut rho u v (W - 4) = 0 ∧
  WeightedCut rho u v (W - 5) = 0) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.AncestralCutStart

example (t P : Nat) (d p g : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.ActualAncestralReturns t P d p g ↔
    (ActualThirdBranchHistory t P d p g ∧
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
    (columnSum w W 3 = 1 →
      Actual12117117Ancestry (t - 5) W w ∧
      ∃ v u rho a L,
        SameAncestralWords (t - 5) W w v u rho a L ∧
        ThreeNongrowingHistory W
          (columnSum rho W) (columnSum u W) (columnSum v W) (columnSum w W) ∧
        AncestralCutStart W (columnSum rho W) (columnSum u W) (columnSum v W) ∧
        AncestralIn W P (columnSum rho W) (columnSum u W) (columnSum v W)
          (columnSum w W) (columnSum d P) p 4 = 31 ∧
        AncestralOut W P (columnSum rho W) (columnSum u W) (columnSum v W)
          (columnSum w W) (columnSum d P) p 4 = 15 ∧
        ∃ k r, 1 ≤ k ∧ 5 ≤ 3 + k ∧ 3 + k ≤ (P - 1) / 2 ∧
          GrowingCoupledLowExit W P (columnSum w W) (columnSum d P) p g (3 + k) ∧
          (∀ i, i < k →
            GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g (3 + i)) ∧
          AncestralReturnData W P
            (columnSum rho W) (columnSum u W) (columnSum v W)
            (columnSum w W) (columnSum d P) p g (3 + k) r)) := Iff.rfl
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.ActualAncestralReturns

example
    (tau W : Nat) (w : Nat → Nat)
    (history : Actual12117117Ancestry tau W w) :
    Actual12117117Ancestry tau W w ∧
    ∃ v u rho a L,
      SameAncestralWords tau W w v u rho a L ∧
      ThreeNongrowingHistory W
        (columnSum rho W) (columnSum u W) (columnSum v W) (columnSum w W) ∧
      AncestralCutStart W (columnSum rho W) (columnSum u W) (columnSum v W) :=
  Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retained_actual_ancestral_words tau W w history
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retained_actual_ancestral_words

example
    (t P : Nat) (d p g : Nat → Nat)
    (old : ActualThirdBranchHistory t P d p g) :
    ActualAncestralReturns t P d p g :=
  Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retain_existing_true_ancestry_returns t P d p g old
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.retain_existing_true_ancestry_returns

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (fourth : Next349FourthData P P (columnSum d P) p g)
    (start : NineBandAt P g 3) :
    ActualAncestralReturns t P d p g :=
  Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.same_actual_ancestry_to_return t P d p g ht old fourth start
#print axioms Direct196Nongrowth.TwoEntryActualAncestralReturnBalance.same_actual_ancestry_to_return
