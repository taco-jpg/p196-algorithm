import P196.Direct196Nongrowth.KFourUnitFourEarlierImageActual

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
open Direct196Nongrowth.KFourUnitFourEarlierImageCore

open Direct196Nongrowth.KFourUnitFourEarlierImageActual
set_option autoImplicit false
set_option Elab.async false

example (t R : Nat) (z : Nat → Nat) (h : OriginalEarlierImage t R z) :
  12 ≤ t ∧
  ∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (t - 9)) w K ∧
      step (orbit 196 (t - 9)) = orbit 196 (t - 8) ∧
      SameIncomingDigits w z K R ∧ PreviousPrefixCases w z K R ∧
      carry (columnSum w K) K = 1 ∧ columnSum z R 2 = 9 ∧
      Canonical (orbit 196 (t - 10)) v J ∧
      step (orbit 196 (t - 10)) = orbit 196 (t - 9) ∧
      SameIncomingDigits v w J K ∧ EarlierPrefix v w J K ∧
      CoupledEarlierThird v w z J K R ∧
      (∃ i, 3 ≤ i ∧ i < J ∧ 2 * i < J ∧ 10 ≤ columnSum v J i) ∧
      ¬ Palindrome (orbit 196 (t - 9)) ∧
      ¬ Palindrome (orbit 196 (t - 10)) := by
  exact ⟨h.time_lower, h.actual_earlier⟩

#check @OriginalEarlierImage
#print axioms OriginalEarlierImage
