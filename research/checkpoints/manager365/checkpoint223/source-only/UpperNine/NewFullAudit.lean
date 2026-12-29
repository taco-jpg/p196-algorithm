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
    (P Q Z Y A B G E : Nat → Nat) (K V U : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1) (hK : 5 ≤ K)
    (hYLow : carry Y 3 = 0) (hYBack : backCarry Y (K + 1) 3 = 1)
    (hZLow : carry Z 3 = 1) (hZBack : backCarry Z (K + 1) 3 = 0)
    (hQLow : carry Q 3 = 0)
    (hALow : carry A 3 = 1) (hA7 : A 3 = 7)
    (hQ15 : Q 3 = 15) (hQ9 : Q 4 = 9)
    (hBBack : backCarry B U 4 = 0) : False :=
  @Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.zero_third_upper_nine_impossible P Q Z Y A B G E K V U hRows hC hVK hK hYLow hYBack hZLow hZBack hQLow hALow hA7 hQ15 hQ9 hBBack

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.zero_third_upper_nine_impossible

example
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    ((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      columnSum x V 3 ≠ 6 ∧
      (∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum e L 3 ≠ 3 ∧ columnSum e L 3 ≠ 4))) ∧
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
      EarlierRowsRetained t R z w K v J →
      FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K →
      columnSum w K 2 = 0 →
      ∀ j k,
        RetainedDepartureAt (columnSum x V) (columnSum b U)
          (columnSum g W) (columnSum e L) (columnSum y M)
          (columnSum z R) V U j k →
        j = 3 → columnSum x V 3 = 7 → columnSum w K 3 = 15 →
        columnSum w K 4 ≠ 9 ∧
          (∀ m, FirstHighCut (columnSum v J) K 3 m → m ≤ 4)) :=
  @Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.same_supplied_zero_third_upper_nine t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow.same_supplied_zero_third_upper_nine
