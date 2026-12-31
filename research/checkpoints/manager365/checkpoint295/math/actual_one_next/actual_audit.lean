import P196.Direct196Nongrowth.TwoEntryActualOneNextContraction

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext

set_option autoImplicit false
set_option Elab.async false

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 7) : False :=
  Direct196Nongrowth.TwoEntryActualOneNextContraction.actual_1211717_impossible tau H d ht hcan hprefix h3 h4

#print axioms Direct196Nongrowth.TwoEntryActualOneNextContraction.actual_1211717_impossible

example
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (start : CoupledNineAt P (columnSum d P) p g 3) :
    ActualGrowingCoupledPredecessor t P d p g ∧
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
        p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9) :=
  Direct196Nongrowth.TwoEntryActualOneNextContraction.retain_existing_one_next t P d p g ht old start

#print axioms Direct196Nongrowth.TwoEntryActualOneNextContraction.retain_existing_one_next

