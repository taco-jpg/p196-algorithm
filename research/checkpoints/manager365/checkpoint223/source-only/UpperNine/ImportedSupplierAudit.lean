import P196.Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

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
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourMiddleTerminalCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

set_option autoImplicit false
set_option Elab.async false



example
    (q z : Nat → Nat) (K a : Nat)
    (hQ : Admissible K q) (hZ : Admissible (K + 1) z)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < K + 1 → nextColumns q K i = z i)
    (ha0 : 0 < a) (ha : a ≤ K)
    (hCut : Direct196Nongrowth.KFourGrowingNineLowObstruction.GrowingNineLowCut q z K a) : False :=
  @Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible q z K a hQ hZ hGrow hMap ha0 ha hCut

#print axioms Direct196Nongrowth.KFourGrowingNineLowObstruction.growing_nine_low_cut_impossible

example
    (P Q Z Y A : Nat → Nat) (K a m i j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hi : i < m) (hOdd : Q i % 2 = 1)
    (hij : i < j) (hjm : j < m) :
    Q j = 9 :=
  @Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix P Q Z Y A K a m i j hR hFirst hi hOdd hij hjm

#print axioms Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore.first_high_odd_locks_suffix
