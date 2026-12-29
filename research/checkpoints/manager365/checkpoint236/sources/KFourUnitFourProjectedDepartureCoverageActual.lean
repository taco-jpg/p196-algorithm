import P196.Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
import P196.Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore

/-!
Universal necessary departure classification on the literal original29 caller.
The retained tuple types are imported unchanged from the selected universal
projection. This theorem returns a cut and parity coverage for each supplied
tuple; it does not produce an earlier tuple or the old actual-wrapper parent.
No old declaration or stronger conclusion is replaced.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourProjectedDepartureCoverageActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

open Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore
open Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore

set_option autoImplicit false
set_option Elab.async false

private theorem same_projected_initial_prefix
    (t U V R M : Nat) (b x z y : Nat → Nat)
    (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hKeep : ProjectedEarlierRowsRetained t R z w K v J)
    (hZero : columnSum w K 2 = 0) :
    PrefixInitial (columnSum v J) (columnSum w K)
      (columnSum z R) (columnSum y M) K 3 := by
  have hZ := hp.2
  rcases hZ with ⟨_, _, _, _, _, _, hZ0, hZ1, _, _, _, _, _, hZcases⟩
  have hZ2 : columnSum z R 2 = 4 ∨ columnSum z R 2 = 9 ∨
      columnSum z R 2 = 6 := by
    rcases hZcases with h | h | h
    · exact Or.inl h.2.1
    · exact Or.inr (Or.inl h.2.1)
    · exact Or.inr (Or.inr h.2.1)
  obtain ⟨_ht, _w, _K, _hw, _hWZ, _hEdge, _hPrefix, _hGrow, hNine⟩ :=
    actual_predecessor_grows t R z hz hZ0 hZ1 hZ2
  have hSelected :
      columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧
      carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9 := by
    rcases hZcases with h | h | h
    · have hFour := h.2.1
      omega
    · exact h
    · have hSix := h.2.1
      omega
  rcases hSelected with ⟨hY2, _hZ2, hZlow, hZback, _hz2, _hzh2⟩
  have hYparts := hp.1.2
  rcases hYparts with ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh,
    _hY0, _hY1, _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩
  have hYlow : carry (columnSum y M) 3 = 0 := by
    rcases hYcases with hn | hf
    · exact hn.2.1
    · have h14 := hf.1
      omega
  rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9,
    _hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
  have hJK : J = K := hVPrefix.width
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hc := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMK : M = K + 1 := by omega
  have hInitial :
      Direct196Nongrowth.KFourUnitFourGenuinePrefixCore.PrefixInitial
        (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M) K 3 := by
    rcases hCoupled with hz0 | hz9
    · rcases hz0 with ⟨_hK6, hQ2, _hP2, _hPlow, hPback, _hw2, _hwh2,
        hQlow, _hQback2, _hQback3, _hz2, _hzh2⟩
      refine ⟨?_, ?_, hQlow, hZlow, ?_, hYlow, ?_⟩
      · simpa only [Nat.reduceSub] using hQ2
      · simpa only [hJK] using hPback
      · simpa only [hRK] using hZback
      · simpa only [hMK] using hYback
    · have hQ9 := hz9.2.1
      omega
  exact hInitial

def SameProjectedDepartureCoverage (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    ProjectedEarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    ProjectedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 → j < m →
    BadOrderGenuineCut (columnSum v J) (columnSum w K)
      (columnSum z R) (columnSum y M) K j ∧
    (SelectedOddCut (samePrefixCut (columnSum v J) (columnSum w K)
        (columnSum z R) (columnSum y M) K j) ∨
      SelectedEvenCut (samePrefixCut (columnSum v J) (columnSum w K)
        (columnSum z R) (columnSum y M) K j))

/-- Full original29 input contract, with no existence or ordering added.
The output concerns every SAME retained tuple in the strict bad-order case. -/
theorem same_supplied_projected_departure_coverage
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
    SameProjectedDepartureCoverage t L W U V R M e g b x z y := by
  have _retained_hF := hF
  have _retained_hb := hb
  have _retained_hwidth := hwidth
  have _retained_hcolumns := hcolumns
  have _retained_hmodes := hmodes
  have _retained_hx := hx
  have _retained_hy := hy
  have _retained_hZY := hZY
  have _retained_hYX := hYX
  have _retained_hXB := hXB
  have _retained_h0 := h0
  have _retained_h1 := h1
  have _retained_h2 := h2
  intro w K v J m j k hKeep hRows hFirst hTail hZero hBad
  have hInitial := same_projected_initial_prefix
    t U V R M b x z y w K v J hz hp hKeep hZero
  rcases hTail with ⟨hj, _hjU, _hhalf, _hBband, _hEband,
    _hNine, _hExit, _hjk, _hkU, _hkhalf, _hHigh, hAband,
    _hIncoming, hLower, hUpper, _hRest⟩
  have hBand : ∀ i, 3 ≤ i → i < j → columnSum x V i = 9 := by
    intro i hi hij
    exact (hAband i hi hij).1
  have hCut := bad_order_genuine_cut
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) K m j hRows hFirst hInitial hBand hj hBad
  refine ⟨hCut, ?_⟩
  exact bad_order_departure_coverage
    (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
    (columnSum x V) K m j hRows hFirst hCut.prefix_certificate
    hj hBad hLower hUpper

#print axioms SameProjectedDepartureCoverage
#print axioms same_supplied_projected_departure_coverage

end Direct196Nongrowth.KFourUnitFourProjectedDepartureCoverageActual
