import P196.Direct196Nongrowth.KFourUnitFourZeroThirdQ01TerminalActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

/-!
The unchanged original29 supplies the SAME row tuple and all room used
below. The Q01 profile is a case condition of the universal conclusion,
not an added caller hypothesis. The original result remains first.
The two adjacent minima remain explicit. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderActual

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

set_option autoImplicit false
set_option Elab.async false

def SameRetainedQ01Order (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    Q01DepartureCut (columnSum w K) (columnSum z R) (columnSum y M) K j →
    m ≤ j + 2 ∧
    (m ≤ j ∨ m = j + 1 ∨ m = j + 2) ∧
    (j + 1 < m →
      Q01SurvivingCut (columnSum w K) (columnSum z R) (columnSum y M)
        (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K V U j ∧
      j + 1 + 1 + 1 ≤ k)

theorem same_supplied_zero_third_q01_order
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
  (  (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdOrderReduction t L W U V R M e g b x z y) ∧
    SameRetainedElevenBoundary t L W U V R M e g b x z y) ∧
    SameRetainedQ01Terminal t L W U V R M e g b x z y) ∧
    SameRetainedQ01Order t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_q01_terminal
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero hCut
  have hC := (hOld.1.1.2 w K v J m j k hKeep hRows hFirst hTail hZero).1
  have hTailCopy := hTail
  rcases hTailCopy with ⟨hj, _hjU, hHalf, _hBband, _hEband, hNineCut, hExit,
    _hjk, _hk, _hkHalf, _hHigh, _hAband, hIncoming, hALower, hAUpper,
    hALow, hBValue, hEBalance, _hEValue, hLow, _hBandLow, _hGuard,
    _hNotSix, _hNotSeven, _hFourFollowing, hZeroFollowing, _hOneFollowing,
    hTwoFollowing, _hTail⟩
  have hWidth := hC.width
  have hRoom : j + 1 + 1 < V := by omega
  have hDeparture : RetainedDeparture (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U j :=
    ⟨hIncoming, hALower, hAUpper, hALow, hBValue, hEBalance, hNineCut, hExit, hLow⟩
  have hZeroNext : columnSum e L j = 0 →
      ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U j :=
    fun hE => (hZeroFollowing hE).1
  have hBound := q01_minimum_at_most_two_after
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U m j hRows hFirst hC hRoom hDeparture hZeroNext hTwoFollowing (by omega) hCut
  have hCases : m ≤ j ∨ m = j + 1 ∨ m = j + 2 := by omega
  refine ⟨hBound, hCases, ?_⟩
  intro hLong
  have hOdd : columnSum w K (j - 1) % 2 = 1 := by rw [hCut.previous]
  have hCurrent := first_high_odd_locks_suffix
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) K 3 m (j - 1) j hRows hFirst (by omega) hOdd (by omega) (by omega)
  have hNext := first_high_odd_locks_suffix
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) K 3 m (j - 1) (j + 1) hRows hFirst
    (by omega) hOdd (by omega) hLong
  have hSurvivor := q01_after_two_nines
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U j hRows hC hRoom hDeparture hZeroNext hTwoFollowing
    (by omega) (by have hValid := hFirst.valid; omega) hCut hCurrent hNext
  have hTerminal := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero
    hSurvivor.emitted_current hSurvivor.source_next
  exact ⟨hSurvivor, hTerminal.2⟩


def SameRetainedQ01AdjacentTwo (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    Q01DepartureCut (columnSum w K) (columnSum z R) (columnSum y M) K j →
    m = j + 2 →
    Q01AdjacentTwoCell (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
      (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K V U j

theorem same_supplied_zero_third_q01_adjacent_two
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
  (  (  (((((((columnSum e L 1 = 1 →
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
    SameRetainedQ01AdjacentTwo t L W U V R M e g b x z y := by
  have hOld := same_supplied_zero_third_q01_order
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero hCut hAdjacent
  have hResult := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero hCut
  have hLong : j + 1 < m := by omega
  have hSurvivor := (hResult.2.2 hLong).1
  have hj := hTail.1
  have hIndex : m = j + 1 + 1 := by omega
  have hFirstAt : FirstHighCut (columnSum v J) K 3 (j + 1 + 1) := by
    simpa only [hIndex] using hFirst
  exact q01_adjacent_two_cell
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
    K V U j hRows hFirstAt (by omega) hCut hSurvivor


#print axioms SameRetainedQ01Order
#print axioms same_supplied_zero_third_q01_order

#print axioms SameRetainedQ01AdjacentTwo
#print axioms same_supplied_zero_third_q01_adjacent_two

end Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderActual

