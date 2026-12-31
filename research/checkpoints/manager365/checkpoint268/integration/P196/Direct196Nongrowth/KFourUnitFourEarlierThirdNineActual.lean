import P196.Direct196Nongrowth.KFourUnitFourEarlierImageActual
import P196.Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit

/-! SOURCE_ONLY_UNCOMPILED. Original29 attachment of the complete
nine-arm restriction. The original result is retained literally, and
the same supplied predecessor witnesses carry every old field plus
the complete original twelve-conjunct nine alternative. -/
namespace Direct196Nongrowth.KFourUnitFourEarlierThirdNineActual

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
open Direct196Nongrowth.KFourUnitFourEarlierThirdNineOrbit

set_option autoImplicit false
set_option Elab.async false

/-- Retains the original29 result and strengthens its SAME earlier witnesses. -/
theorem same_supplied_earlier_nine_image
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
    (((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    (∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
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
      ¬ Palindrome (orbit 196 (t - 10)) ∧
      (7 ≤ K ∧ columnSum w K 2 = 9 ∧ columnSum v J 2 = 4 ∧
    carry (columnSum v J) 3 = 0 ∧ carry (columnSum v J) (J - 3) = 1 ∧
    w 2 = 4 ∧ w (K - 3) = 5 ∧
    carry (columnSum w K) 3 = 1 ∧ carry (columnSum w K) (K - 2) = 1 ∧
    carry (columnSum w K) (K - 3) = 1 ∧
    z 2 = 0 ∧ z (R - 3) = 9)) := by
  have hOld := same_supplied_earlier_image
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  obtain ⟨w, K, v, J, hw, hWZ, hEdge, hPrefix, hGrow, hZNine,
    hv, hVW, hIncoming, hEarlier, hThird, hInner, hNotW, hNotV⟩ :=
    hOld.2.actual_earlier
  refine ⟨hOld, w, K, v, J, hw, hWZ, hEdge, hPrefix, hGrow, hZNine,
    hv, hVW, hIncoming, hEarlier, hThird, hInner, hNotW, hNotV, ?_⟩
  exact actual_coupled_earlier_third_nine
    (t - 10) J K R v w z hv hEarlier hThird

#print axioms same_supplied_earlier_nine_image

end Direct196Nongrowth.KFourUnitFourEarlierThirdNineActual
