import P196.Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderActual
import P196.Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

/-!
Original29 attachment of the odd preceding-coefficient departure coverage.
The complete parent result is retained literally as the first conjunct.
Oddness is a case condition inside the universal conclusion, never a new
caller hypothesis. The even-predecessor and adjacent-minimum cases remain open.
SOURCE_ONLY_UNCOMPILED; original29 object context UNBOUND.
-/
namespace Direct196Nongrowth.KFourUnitFourOddDepartureCoverageActual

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

open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore

open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionActual
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

open Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBoundaryTerminalCore

open Direct196Nongrowth.KFourUnitFourZeroThirdQ01TerminalActual
open Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

open Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderActual
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

set_option autoImplicit false
set_option Elab.async false

def SameRetainedOddDepartureCoverage (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    columnSum w K (j - 1) % 2 = 1 →
    m ≤ j + 2 ∧
    (j < m →
      SelectedOddCut (samePrefixCut (columnSum v J) (columnSum w K)
        (columnSum z R) (columnSum y M) K j))

theorem same_supplied_zero_third_odd_departure_coverage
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
  ((  (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdOrderReduction t L W U V R M e g b x z y) ∧
    SameRetainedElevenBoundary t L W U V R M e g b x z y) ∧
    SameRetainedQ01Terminal t L W U V R M e g b x z y) ∧
    SameRetainedQ01Order t L W U V R M e g b x z y) ∧
    SameRetainedOddDepartureCoverage t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_q01_order
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero hOdd
  have hTailCopy := hTail
  rcases hTailCopy with ⟨hj, _hjU, _hHalf, _hBband, _hEband, _hNineCut, _hExit,
    _hjk, _hk, _hkHalf, _hHigh, _hAband, _hIncoming, hALower, hAUpper, _rest⟩
  by_cases hOrder : m ≤ j
  · exact ⟨by omega, by intro hBad; omega⟩
  · have hBad : j < m := by omega
    have hOrderReduction := hOld.1.1.1.2
      w K v J m j k hKeep hRows hFirst hTail hZero
    have hCut := hOrderReduction.2.2.2 hBad
    have hProfile := bad_order_odd_departure_profiles
      (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) K m j hRows hFirst hCut.prefix_certificate
      hj hBad hALower hAUpper hOdd
    have hBound : m ≤ j + 2 := by
      rcases hProfile with h11 | h01
      · have hPrevious : columnSum w K (j - 1) = 9 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.previousQ h11
        have hQLow : carry (columnSum w K) j = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.qLow h11
        have hQBack : carry (columnSum w K) (K - j) = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.qBack h11
        have hZLow : carry (columnSum z R) j = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.zLow h11
        have hYLow : carry (columnSum y M) j = 1 := by
          simpa only [samePrefixCut] using congrArg PrefixCut.yLow h11
        have hShort := hOld.1.1.2
          w K v J m j k hKeep hRows hFirst hTail hZero
          hPrevious hQLow hQBack hZLow hYLow
        omega
      · have hQ01 : Q01DepartureCut (columnSum w K) (columnSum z R)
            (columnSum y M) K j := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa only [samePrefixCut] using congrArg PrefixCut.previousQ h01
          · simpa only [samePrefixCut] using congrArg PrefixCut.qLow h01
          · simpa only [samePrefixCut, backCarry] using congrArg PrefixCut.qBack h01
          · simpa only [samePrefixCut] using congrArg PrefixCut.zLow h01
          · simpa only [samePrefixCut, backCarry] using congrArg PrefixCut.zBack h01
          · simpa only [samePrefixCut] using congrArg PrefixCut.yLow h01
          · simpa only [samePrefixCut, backCarry] using congrArg PrefixCut.yBack h01
        exact (hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero hQ01).1
    exact ⟨hBound, fun _ => hProfile⟩

#print axioms SameRetainedOddDepartureCoverage
#print axioms same_supplied_zero_third_odd_departure_coverage

end Direct196Nongrowth.KFourUnitFourOddDepartureCoverageActual
