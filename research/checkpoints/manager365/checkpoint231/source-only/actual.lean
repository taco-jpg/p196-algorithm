import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

/-!
Original29 attachment of the eliminated Q-11/Z-zero profile.
The complete earlier result is retained first. The conclusion is a
profile-specific bound m<=j+1, not the still-missing m<=j theorem.
The Q-01 profile and both adjacent minimum cases in the remaining
profiles stay open. SOURCE_ONLY_UNCOMPILED; actual context UNBOUND.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryActual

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

set_option autoImplicit false
set_option Elab.async false

def SameRetainedElevenBoundary (t L W U V R M : Nat)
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
    m ≤ j + 1

theorem same_supplied_zero_third_eleven_boundary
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
    SameRetainedZeroThirdOrderReduction t L W U V R M e g b x z y) ∧
    SameRetainedElevenBoundary t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_order_reduction
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k _hKeep hRows hFirst hTail _hZero
    hPrevious hQLow hQBack hZLow hYLow
  rcases hTail with ⟨hj, _hjU, _hjHalf, _hBband, _hEband, _hCut, _hExit,
    _hjk, _hk, _hkHalf, _hHigh, _hAband, _hIncoming, hALower, _hTail⟩
  by_cases hOrder : m ≤ j + 1
  · exact hOrder
  · have hLong : j + 1 < m := by omega
    have hOdd : columnSum w K (j - 1) % 2 = 1 := by
      rw [hPrevious]
    have hCurrent := first_high_odd_locks_suffix
      (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K 3 m (j - 1) j
      hRows hFirst (by omega) hOdd (by omega) (by omega)
    have hNext := first_high_odd_locks_suffix
      (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K 3 m (j - 1) (j + 1)
      hRows hFirst (by omega) hOdd (by omega) hLong
    have hRoom : j + 1 < K := Nat.lt_trans hLong hFirst.valid
    have hBoundary := eleven_zero_boundary
      (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K j hRows
      (by omega) hRoom hPrevious hCurrent hNext hQLow hQBack hZLow hYLow
    rcases hBoundary with ⟨_, _, _, _, _, _, _, _, hAThree⟩
    omega

#print axioms SameRetainedElevenBoundary
#print axioms same_supplied_zero_third_eleven_boundary

end Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryActual

