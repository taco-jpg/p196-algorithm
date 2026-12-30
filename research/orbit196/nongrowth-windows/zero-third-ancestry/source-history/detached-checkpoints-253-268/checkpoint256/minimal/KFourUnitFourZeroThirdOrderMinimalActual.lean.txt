import P196.Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
import P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore

/-!
Minimal original29 order attachment. Existing projected retained
predicates are imported literally. The actual source is obtained once
from the admitted ancestry provider and used for both bounds.
No late m5/source-six Actual chain is imported.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

set_option autoImplicit false
set_option Elab.async false

/-- The two earlier clocks are derived from the SAME canonical source.
The canonical-width bound supplies t ≥ 13; no extra history premise is used. -/
theorem actual_three_four_ten_source_lower
    (t J : Nat) (u : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u J)
    (hJ5 : 5 ≤ J)
    (h0 : columnSum u J 0 = 3)
    (h1 : columnSum u J 1 = 4)
    (h2 : columnSum u J 2 = 10) :
    13 ≤ t ∧ 8 ≤ columnSum u J 3 := by
  obtain ⟨f, F, hf, _hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 11)
  have hFJ := (SevenColumnKernel.PalindromeBridge.canonical_unique hf hu).1
  have ht : 13 ≤ t := by omega
  obtain ⟨v, H, hv⟩ := canonical_exists (orbit 196 (t - 12))
    (orbit_positive 196 (by decide) (t - 12))
  obtain ⟨w, N, hw⟩ := canonical_exists (orbit 196 (t - 13))
    (orbit_positive 196 (by decide) (t - 13))
  have hTime13 : t - 13 + 1 = t - 12 := by omega
  have hStep13 : step (orbit 196 (t - 13)) = orbit 196 (t - 12) := by
    change orbit 196 (t - 13 + 1) = orbit 196 (t - 12)
    rw [hTime13]
  have hTime12 : t - 12 + 1 = t - 11 := by omega
  have hStep12 : step (orbit 196 (t - 12)) = orbit 196 (t - 11) := by
    change orbit 196 (t - 12 + 1) = orbit 196 (t - 11)
    rw [hTime12]
  have hWR := canonical_step_digits
    (orbit 196 (t - 13)) (orbit 196 (t - 12)) N H w v hw hv hStep13
  have hRS := canonical_step_digits
    (orbit 196 (t - 12)) (orbit 196 (t - 11)) H J v u hv hu hStep12
  have hW := NormalizationBridge.canonical_admissible _ _ _ hw
  have hBound :=
    Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.two_step_three_four_ten_source_lower
      (columnSum w N) (columnSum v H) (columnSum u J) N H J
      hW hWR.width hWR.columns hRS.width hRS.columns hJ5 h0 h1 h2
  exact ⟨ht, hBound.2⟩

#print axioms actual_three_four_ten_source_lower

/-- The supplied zero-third tuple has derived order and therefore
satisfies the existing conditional preceding-pair exclusion. This
predicate adds no tuple existence or preceding-nine premise. -/
def SameProjectedZeroThirdOrderAndExclusion (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    ProjectedEarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    ProjectedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∧
    ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9)

theorem same_supplied_zero_third_order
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
    SameProjectedZeroThirdExclusion t L W U V R M e g b x z y ∧
    SameProjectedZeroThirdOrderAndExclusion t L W U V R M e g b x z y := by

  have hOld :=
    Direct196Nongrowth.KFourUnitFourZeroThirdUniversalActual.same_supplied_zero_third_exclusion
      t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
      hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  have hOrder : m ≤ j := by
    by_cases hmj : m ≤ j
    · exact hmj
    · have hBad : j < m := by omega
      rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, hZ9,
        hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
      have hJK : J = K := hVPrefix.width
      have hRK : R = K + 1 := by
        rcases hWPrefix with hng0 | hg
        · have hc := hng0.2.1
          omega
        · exact hg.1
      have hRM : R = M := hp.2.1
      have hMK : M = K + 1 := by omega
      have hJ5 : 5 ≤ J := hVPrefix.room
      have hInitial :
          columnSum v J 2 = 0 ∧
          backCarry (columnSum v J) K 3 = 0 ∧
          carry (columnSum w K) 3 = 0 ∧
          backCarry (columnSum w K) K 2 = 0 := by
        rcases hCoupled with hz0 | hz9
        · rcases hz0 with ⟨_hK6, _hQ2, hP2, _hPlow, hPback,
            _hw2, _hwh2, hQlow, hQback, _hQinner, _hz2, _hzh2⟩
          refine ⟨hP2, ?_, hQlow, hQback⟩
          simpa only [backCarry, hJK] using hPback
        · have hQ9 := hz9.2.1
          omega
      obtain ⟨_ht, u, hu, _hStep, hMap, hng, hports⟩ :=
        actual_six_nine_zero_predecessor t J v hv hJ5
          hVPrefix.outer hVPrefix.second hInitial.1
      have hBound := actual_three_four_ten_source_lower t J u hu hJ5
        hports.outer hports.second hports.third
      rcases hp.2 with ⟨_hRM, _hZng, _hy0, _hyLast, _hy1, _hyHigh,
        _hZ0, _hZ1, _hZlo1, _hZlo2, _hZb1, _hZb2, _hExcluded, hZcases⟩
      have hSelected : columnSum y M 2 = 9 ∧
          carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 := by
        rcases hZcases with h4 | h9 | h6
        · have hc := h4.2.1
          omega
        · exact ⟨h9.1, h9.2.2.1, h9.2.2.2.1⟩
        · have hc := h6.2.1
          omega
      rcases hp.1.2 with ⟨_hMV, _hYng, _hx0, _hxlast, _hx1, _hxhigh,
        _hY0, _hY1, _hYlow1, _hYlow2, _hYback1, _hYback2, hYback, hYcases⟩
      have hYlow : carry (columnSum y M) 3 = 0 := by
        rcases hYcases with hn | hf
        · exact hn.2.1
        · have h14 := hf.1
          have h9 := hSelected.1
          omega
      have hS : Admissible K (columnSum u J) := by
        simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hu
      have hSng : carry (columnSum u J) K = 0 := by simpa only [hJK] using hng
      have hSP : ∀ i, i < K →
          nextColumns (columnSum u J) K i = columnSum v J i := by
        intro i hi
        have h := hMap.columns i (by omega)
        simpa only [hJK] using h
      have hZb : backCarry (columnSum z R) (K + 1) 3 = 0 := by
        simpa only [backCarry, hRK] using hSelected.2.2
      have hYb : backCarry (columnSum y M) (K + 1) 3 = 1 := by
        simpa only [backCarry, hMK] using hYback
      rcases hTail with ⟨hj, _hjU, _hRoom, _hBband, _hEband, _hCut, _hExit,
        _hjk, _hkU, _hHalf, _hHighE, hAband, _hAcut, _hAlo, hAupper, _hRest⟩
      have hBand : ∀ i, 3 ≤ i → i < j → columnSum x V i = 9 := by
        intro i hi hij
        exact (hAband i hi hij).1
      have hPortsK : SixNineZeroPorts (columnSum u J) v K := by
        simpa only [hJK] using hports
      have hSback : backCarry (columnSum u J) K 3 = 0 := by
        simpa only [backCarry] using hPortsK.back3
      have hReset := first_source_reset_at_three
        (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K m j
        hS hSng hSP hRows hFirst hPortsK.low3 hSback
        hInitial.2.1 hZero hInitial.2.2.1 hInitial.2.2.2
        hSelected.2.1 hZb hYlow hYb hj hBand hAupper hBad
      have hLower : 8 ≤ columnSum u J 3 := hBound.2
      have hUpper : columnSum u J 3 ≤ 4 := hReset.1
      omega
  exact ⟨hOrder, hOld w K v J m j k hKeep hRows hFirst hTail hZero hOrder⟩

#print axioms SameProjectedZeroThirdOrderAndExclusion
#print axioms same_supplied_zero_third_order

end Direct196Nongrowth.KFourUnitFourZeroThirdOrderMinimalActual
