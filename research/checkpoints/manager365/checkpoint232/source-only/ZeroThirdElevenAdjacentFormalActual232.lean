import P196.Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdElevenAdjacentCore

/-!
Source-only original29 attachment of the adjacent two-cell relation.
All original inputs and the whole frozen parent result remain literal.
The equality m=j+1 is a conditional residual case, not a new caller
hypothesis. Neither cell is asserted to be a complete word or orbit.
No m<=j conclusion is claimed.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdElevenAdjacentActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdElevenAdjacentCore

set_option autoImplicit false
set_option Elab.async false

def SameRetainedElevenAdjacent (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    columnSum w K (j - 1) = 9 →
    carry (columnSum w K) j = 1 →
    carry (columnSum w K) (K - j) = 1 →
    carry (columnSum z R) j = 1 →
    carry (columnSum y M) j = 1 →
    m = j + 1 →
    ElevenAdjacentPorts (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) K V U j

theorem same_supplied_zero_third_eleven_adjacent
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
    (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdOrderReduction t L W U V R M e g b x z y) ∧
    SameRetainedElevenBoundary t L W U V R M e g b x z y) ∧
    SameRetainedElevenAdjacent t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_eleven_boundary
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
    hPrevious hQLow hQBack hZLow hYLow hAt
  have hC := (hOld.1.2 w K v J m j k
    hKeep hRows hFirst hTail hZero).1
  have hVK : V = K + 1 := by
    have hRM : R = M := hp.2.1
    have hMV : M = V := hp.1.2.1
    have hRK : R = K + 1 := by
      obtain ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hRest⟩ := hKeep
      rcases hWPrefix with hng | hg
      · have hNoGrowth := hng.2.1
        omega
      · exact hg.1
    omega
  rcases hTail with ⟨hj, _hjU, _hjHalf, _hBband, _hEband,
    hCut, hExit, _hjk, _hk, _hkHalf, _hHigh, _hAband,
    hIncoming, hALower, hAUpper, hANext, hBValue, hEmit, _hEmitExact,
    hLowCut, _hLowBand, _hGuard, _hNeSix, _hNotSeven, _hFour,
    _hZeroNext, _hOne, _hTwo, _hThree, hZeroFollow, _hReverse⟩
  have hD : RetainedDeparture (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U j :=
    ⟨hIncoming, hALower, hAUpper, hANext, hBValue,
      hEmit, hCut, hExit, hLowCut⟩
  have hFirstAt : FirstHighCut (columnSum v J) K 3 (j + 1) := by
    simpa only [hAt] using hFirst
  exact eleven_adjacent_ports
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U j hRows hFirstAt hC hD hVK hj hPrevious
    hQLow hQBack hZLow hYLow hZeroFollow

#print axioms SameRetainedElevenAdjacent
#print axioms same_supplied_zero_third_eleven_adjacent

end Direct196Nongrowth.KFourUnitFourZeroThirdElevenAdjacentActual
