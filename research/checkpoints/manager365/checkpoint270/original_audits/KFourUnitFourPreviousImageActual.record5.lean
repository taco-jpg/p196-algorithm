import P196.Direct196Nongrowth.KFourUnitFourPreviousImageActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore


open Direct196Nongrowth.KFourUnitFourReverseContinuation
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry

open Direct196Nongrowth.KFourUnitFourPreviousImageActual
set_option autoImplicit false
set_option Elab.async false

example (t R M : Nat) (z y : Nat → Nat) (h : OriginalPreviousImage t R M z y) :
    (11 ≤ t) ∧
    (∃ (w : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t - 9)) w K ∧
      step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
      SameIncomingDigits w z K R ∧ PreviousPrefixCases w z K R ∧
      carry (columnSum w K) K = 1 ∧ columnSum z R 2 = 9 ∧
      ¬ Palindrome (orbit 196 (t - 9))) ∧
    (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
    carry (columnSum z R) 3 = 1 ∧
    carry (columnSum z R) (R - 3) = 0 ∧
    y 2 = 0 ∧ y (M - 3) = 9) ∧
    (¬ (z 0 = 1 ∧ z (R - 1) = 2 ∧ z 1 = 4 ∧ z (R - 2) = 8)) ∧
    (orbit 196 (t - 8) ≠
      Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedValue 0) := by
  exact ⟨h.time_lower, h.actual_predecessor, h.selected_old_third, h.excluded_four_eight, h.fixed_allocation_excluded⟩

#check @Direct196Nongrowth.KFourUnitFourPreviousImageActual.OriginalPreviousImage
#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageActual.OriginalPreviousImage
