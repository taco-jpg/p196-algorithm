import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore
import P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore

/-!
Original29 low-source attachment to the exact u/r returned by the
whole retained SmallZPulseActual parent. All original inputs remain
literal. No replacement existential source or exit is selected.
SOURCE_ONLY_UNCOMPILED; actual provider context remains UNBOUND.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdSelectorActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore

set_option autoImplicit false
set_option Elab.async false

def SameRetainedSmallZLowPulse (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))

theorem same_supplied_small_z_low_pulse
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
    (
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y := by
  have hOld := same_supplied_small_z_pulse
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · have hBad : j < m := by omega
    have hSupplied := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero
    rcases hSupplied with hOtherOrder | hSupplied
    · exact False.elim (hOrder hOtherOrder)
    · apply Or.inr
      obtain ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh⟩ :=
        hSupplied
      refine ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh, ?_⟩
      intro hSmall hLowSource
      rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, hZ9,
        _hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
      have hJK : J = K := hVPrefix.width
      have hRK : R = K + 1 := by
        rcases hWPrefix with hng0 | hg
        · have hc := hng0.2.1
          omega
        · exact hg.1
      have hRM : R = M := hp.2.1
      have hMK : M = K + 1 := by omega
      have hInitial :
          backCarry (columnSum v J) K 3 = 0 ∧
          carry (columnSum w K) 3 = 0 ∧
          backCarry (columnSum w K) K 2 = 0 := by
        rcases hCoupled with hz0 | hz9
        · rcases hz0 with ⟨_hK6, _hQ2, _hP2, _hPlow, hPback,
            _hw2, _hwh2, hQlow, hQback, _hQinner, _hz2, _hzh2⟩
          refine ⟨?_, hQlow, hQback⟩
          simpa only [backCarry, hJK] using hPback
        · have hQ9 := hz9.2.1
          omega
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
      have hPrefixInitial :
          PrefixInitial (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) K 3 := by
        refine ⟨?_, hInitial.1, hInitial.2.1, hSelected.2.1, hZb, hYlow, hYb⟩
        simpa only [Nat.reduceSub] using hZero
      have hPortsK : SixNineZeroPorts (columnSum u J) v K := by
        simpa only [hJK] using hports
      have hSback : backCarry (columnSum u J) K 3 = 0 := by
        simpa only [backCarry] using hPortsK.back3
      have hReset := first_source_reset_at_three
        (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K m j
        hS hSng hSP hRows hFirst hPortsK.low3 hSback
        hInitial.1 hZero hInitial.2.1 hInitial.2.2
        hSelected.2.1 hZb hYlow hYb hj hBand hAupper hBad
      have hStart : columnSum v J 3 =
          2 * columnSum u J 3 + 1 + backCarry (columnSum u J) K 4 :=
        hReset.2.2.1
      have hRef := small_z_low_source_pulse_refinement
        (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K m j r
        hS hSng hSP hReset.2.1 hStart hRows hFirst hPrefixInitial
        hBand hClassified hSmall hLowSource
      have hBoundary := small_z_low_source_ancestral_boundary
        (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) v K m j r hRef.1 hPortsK
      refine ⟨hRef, hBoundary.1, ?_⟩
      intro hEleven
      obtain ⟨_hr5, q, hRe, hqr⟩ := hBoundary.2 hEleven
      have hAtQ := hRef.2 q hRe hqr
      have hGap : q + 2 ≤ r := hAtQ.2.2 hEleven
      have hq4 : 4 ≤ q := hRe.1
      have hr6 : 6 ≤ r := by omega
      exact ⟨hr6, q, hRe, hqr, hGap, hAtQ.1, hAtQ.2.1⟩

#print axioms SameRetainedSmallZLowPulse
#print axioms same_supplied_small_z_low_pulse

/-- Same original29 inputs and the exact source/exit returned by the whole
previous result. The raw successor is applied only to its r=3 arm. -/
def SameRetainedSmallZR3Boundary (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))

theorem same_supplied_small_z_low_r3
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
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y := by
  have hOld := same_supplied_small_z_low_pulse
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZeroThird
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · have hBad : j < m := by omega
    have hSupplied := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZeroThird
    rcases hSupplied with hOtherOrder | hSupplied
    · exact False.elim (hOrder hOtherOrder)
    · apply Or.inr
      obtain ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh, hLow⟩ :=
        hSupplied
      refine ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh, hLow, ?_⟩
      intro hSmall hLowSource hr3
      have hRef := (hLow hSmall hLowSource).1.1
      have hRef3 : SmallZLowSourceRefinement
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) K m j 3 := by
        simpa only [hr3] using hRef
      rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
        _hv, _hVW, _hVMap, hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
      have hJK : J = K := hVPrefix.width
      have hS : Admissible K (columnSum u J) := by
        simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hu
      have hSng : carry (columnSum u J) K = 0 := by
        simpa only [hJK] using hng
      have hSP : ∀ i, i < K →
          nextColumns (columnSum u J) K i = columnSum v J i := by
        intro i hi
        have h := hMap.columns i (by omega)
        simpa only [hJK] using h
      have hPortsK : SixNineZeroPorts (columnSum u J) v K := by
        simpa only [hJK] using hports
      have hB : Admissible U (columnSum b U) :=
        NormalizationBridge.canonical_admissible _ _ _ hb
      rcases hTail with ⟨_hj, _hjU, _hRoom, _hBband, _hEband, _hCut, _hExit,
        _hjk, _hkU, _hHalf, _hHighE, hAband, _hAcut, hAlo, hAupper,
        _hAnextLow, _hBvalue, hBalance, _hEvalue, _hLowCut, _hOldLowBand,
        _hGuard, _hNotSix, _hNotSeven, hFour, hZero, hOne, hTwo, hThree,
        _hZeroFollow, _hReverseTail⟩
      have hBand : ∀ i, 3 ≤ i → i < j → columnSum x V i = 9 := by
        intro i hi hij
        exact (hAband i hi hij).1
      have hNear := small_z_low_three_near_departure
        (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) v K m j hRows hFirst hRef3 hPortsK hBand
      rcases hNear with hj3 | hj4
      · exact Or.inl hj3
      · apply Or.inr
        have hAtFour : SmallZLowSourceRefinement
            (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
            (columnSum y M) (columnSum x V) K m 4 3 := by
          simpa only [hj4] using hRef3
        have hFrame := small_z_low_three_last_predecessor
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) v K m
          hS hSng hSP hRows hFirst hAtFour hPortsK
          (by omega) (by simpa only [hj4] using hAlo)
          (by simpa only [hj4] using hAupper)
        have hFifth := small_z_low_three_fifth_column
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) K m
          hS hSng hSP hRows hFirst hFrame
        have hBalance4 : columnSum e L 4 + 9 =
            2 * columnSum x V 4 + backCarry (columnSum b U) U 5 := by
          simpa only [hj4, Nat.reduceAdd] using hBalance
        have hZero4 : columnSum e L 4 = 0 →
            ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          intro hE4
          have he : columnSum e L j = 0 := by simpa only [hj4] using hE4
          simpa only [hj4] using (hZero he).1
        have hOne4 : columnSum e L 4 = 1 →
            OneFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hOne
        have hTwo4 : columnSum e L 4 = 2 →
            TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hTwo
        have hThree4 : columnSum e L 4 = 3 →
            ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hThree
        have hFour4 : columnSum e L 4 = 4 →
            FourLowerNext (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hFour
        have hFollowing := small_z_low_three_retained_departure_cases
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) (columnSum b U) (columnSum g W)
          (columnSum e L) K m V U hS hSng hSP hRows hFirst hFrame
          hB hBalance4 hZero4 hOne4 hTwo4 hThree4 hFour4
        exact ⟨hj4, hFrame, hFifth, hFollowing⟩

#print axioms SameRetainedSmallZR3Boundary
#print axioms same_supplied_small_z_low_r3

/-- True-centre exclusion on the SAME retained u/r; every old result remains first. -/
def SameRetainedSmallZR3Centre (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)

theorem same_supplied_small_z_low_r3_centre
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
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y := by
  have hOld := same_supplied_small_z_low_r3
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZeroThird
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · have hSupplied := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZeroThird
    rcases hSupplied with hOtherOrder | hSupplied
    · exact False.elim (hOrder hOtherOrder)
    · apply Or.inr
      obtain ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh, hLow, hR3⟩ :=
        hSupplied
      refine ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh, hLow, hR3, ?_⟩
      intro hSmall hLowSource hr3 hj4 hm5
      have hNear := hR3 hSmall hLowSource hr3
      rcases hNear with hj3 | ⟨_hj4, hFrame, _hFifth, _hFollowing⟩
      · omega
      · rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
          _hv, _hVW, _hVMap, hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
        have hJK : J = K := hVPrefix.width
        have hS : Admissible K (columnSum u J) := by
          simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hu
        have hSng : carry (columnSum u J) K = 0 := by
          simpa only [hJK] using hng
        have hSP : ∀ i, i < K →
            nextColumns (columnSum u J) K i = columnSum v J i := by
          intro i hi
          have h := hMap.columns i (by omega)
          simpa only [hJK] using h
        have hB : Admissible U (columnSum b U) :=
          NormalizationBridge.canonical_admissible _ _ _ hb
        rcases hTail with ⟨_hj, _hjU, _hRoom, _hBband, _hEband, _hCut, _hExit,
          _hjk, _hkU, _hHalf, _hHighE, _hAband, _hAcut, _hAlo, _hAupper,
          _hAnextLow, _hBvalue, hBalance, _hEvalue, _hLowCut, _hOldLowBand,
          _hGuard, _hNotSix, _hNotSeven, _hFour, _hZero, hOne, hTwo, _hThree,
          _hZeroFollow, _hReverseTail⟩
        have hBalance4 : columnSum e L 4 + 9 =
            2 * columnSum x V 4 + backCarry (columnSum b U) U 5 := by
          simpa only [hj4, Nat.reduceAdd] using hBalance
        have hOne4 : columnSum e L 4 = 1 →
            OneFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hOne
        have hTwo4 : columnSum e L 4 = 2 →
            TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hTwo
        exact small_z_low_three_first_high_not_centre
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) (columnSum b U) (columnSum g W)
          (columnSum e L) K m V U hS hSng hSP hRows hFirst hFrame
          hB hBalance4 hOne4 hTwo4 hm5

#print axioms SameRetainedSmallZR3Centre
#print axioms same_supplied_small_z_low_r3_centre

/- The following two private proof bodies are copied from exact062725;
only names/privacy and the one local helper reference are changed. -/
private theorem r3_actual_final_low_context
    (t L W : Nat) (d e g : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g) :
    LowWordContext (columnSum e L) L := by
  have ha := NormalizationBridge.canonical_admissible _ _ _
    hF.full.profiled.run.start
  have hcar := hF.full.profiled.run.literal_carries t L 4 d e
  have h0 : carry (columnSum e L) L = 0 := hcar.1
  have h1 : carry (row1 (columnSum e L) L) L = 0 :=
    hcar.2.1 (by decide)
  have h2 : carry (row2 (columnSum e L) L) L = 0 :=
    hcar.2.2.1 (by decide)
  have hFinal : ∀ i, i < L → row3 (columnSum e L) L i ≤ 9 := by
    intro i hi
    have h := hF.full.profiled.final_low i hi
    have z1 : carry (nextColumns (columnSum e L) L) L = 0 := h1
    simpa only [row3, row2, row1, OverflowCarryNormalization.iterPairs,
      nextWidth, h0, z1, if_true, Nat.reduceSub] using h
  exact ⟨ha, h0, h1, h2, hFinal⟩

private theorem r3_actual_rows_from_ports
    (t L W U V : Nat) (d e g b x : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5)
    (hUV : U = V + 1)
    (hGrowth : carry (columnSum x V) V = 1) :
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U := by
  have hNG : carry (columnSum b U) U = 0 := by
    rcases hmodes with hng | hg
    · exact hng.1
    · have hSource := hg.2.1
      omega
  have hUW : U = W := by
    simpa only [nextWidth, hNG, if_true] using hwidth
  subst W
  have hL : U + 1 = L := hF.incoming_width
  subst L
  have hAB := canonical_step_digits
    (orbit 196 (t - 6)) (orbit 196 (t - 5)) V U x b hx hb hXB
  exact {
    incoming_admissible := NormalizationBridge.canonical_admissible _ _ _ hx
    incoming_growing := hGrowth
    width := hUV
    incoming_columns := hAB.columns
    outgoing := {
      source_admissible := NormalizationBridge.canonical_admissible _ _ _ hb
      middle_admissible := NormalizationBridge.canonical_admissible _ _ _ hF.incoming
      source_nongrowing := hNG
      middle_growing := hF.incoming_carry
      source_columns := hcolumns
      middle_columns := hF.incoming_columns
    }
    final_low := r3_actual_final_low_context t (U + 1) U d e g hF
  }

def SameRetainedSmallZR3CentreRoom (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 →
              13 ≤ K ∧
              (columnSum x V 4 = 4 →
                columnSum e L 4 = 0 ∧ columnSum e L 5 = 0 ∧
                ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
                  (columnSum e L) V U 4 ∧
                (13 ≤ K ∧ (columnSum u J) 5 = 6 ∧ (columnSum v J) 5 = 13 ∧ (columnSum w K) 5 = 7 ∧ (columnSum z R) 5 = 16 ∧
      (columnSum y M) 5 = 14 ∧ (columnSum x V) 5 = 9 ∧
      carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
      carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 6 = 1 ∧
      carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 ≤ 1 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 1 ∧
      carry (columnSum y M) 6 = 1 ∧ backCarry (columnSum y M) (K + 1) 6 = 0)))

theorem same_supplied_small_z_low_r3_centre_room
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
    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y := by
  have hOld := same_supplied_small_z_low_r3_centre
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hC := r3_actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hp.1.1.1 hp.1.1.2.2.1
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZeroThird
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · have hSupplied := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZeroThird
    rcases hSupplied with hOtherOrder | hSupplied
    · exact False.elim (hOrder hOtherOrder)
    · apply Or.inr
      obtain ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh,
        hLow, hR3, hCentre⟩ := hSupplied
      refine ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh,
        hLow, hR3, hCentre, ?_⟩
      intro hSmall hLowSource hr3 hj4 hm5
      have hNear := hR3 hSmall hLowSource hr3
      rcases hNear with hj3 | ⟨_hj4, hFrame, _hFifth, _hFollowing⟩
      · omega
      · rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9,
          _hv, _hVW, _hVMap, hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
        have hJK : J = K := hVPrefix.width
        have hS : Admissible K (columnSum u J) := by
          simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hu
        have hSng : carry (columnSum u J) K = 0 := by
          simpa only [hJK] using hng
        have hSP : ∀ i, i < K →
            nextColumns (columnSum u J) K i = columnSum v J i := by
          intro i hi
          have h := hMap.columns i (by omega)
          simpa only [hJK] using h
        have hVK : V = K + 1 := by
          have hRM : R = M := hp.2.1
          have hMV : M = V := hp.1.2.1
          have hRK : R = K + 1 := by
            rcases hWPrefix with hngW | hgW
            · have hNoGrowth := hngW.2.1
              omega
            · exact hgW.1
          omega
        rcases hTail with ⟨_hj, _hjU, _hRoom, _hBband, _hEband, hCut, hExit,
          hjk, _hkU, hHalf, hHighE, _hAband, hAcut, hAlo, hAupper,
          hAnextLow, hBvalue, hBalance, _hEvalue, hLowCut, _hOldLowBand,
          _hGuard, _hNotSix, _hNotSeven, hFour, hZero, hOne, hTwo, hThree,
          hZeroFollow, _hReverseTail⟩
        have hD4 : RetainedDeparture (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) V U 4 := {
          incoming_cut := by simpa only [hj4] using hAcut
          incoming_lower := by simpa only [hj4] using hAlo
          incoming_upper := by simpa only [hj4] using hAupper
          incoming_next_low := by simpa only [hj4, Nat.reduceAdd] using hAnextLow
          source_value := by simpa only [hj4] using hBvalue
          emitted_balance := by simpa only [hj4, Nat.reduceAdd] using hBalance
          source_cut := by simpa only [hj4] using hCut
          exit := by simpa only [hj4] using hExit
          low_cut := by simpa only [hj4] using hLowCut
        }
        have hZero4 : columnSum e L 4 = 0 →
            ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          intro hE4
          have he : columnSum e L j = 0 := by simpa only [hj4] using hE4
          simpa only [hj4] using (hZero he).1
        have hOne4 : columnSum e L 4 = 1 →
            OneFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hOne
        have hTwo4 : columnSum e L 4 = 2 →
            TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hTwo
        have hThree4 : columnSum e L 4 = 3 →
            ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hThree
        have hFour4 : columnSum e L 4 = 4 →
            FourLowerNext (columnSum x V) (columnSum b U) (columnSum g W)
              (columnSum e L) V U 4 := by
          simpa only [hj4] using hFour
        have hRoom := small_z_low_three_first_high_centre_room
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) (columnSum b U) (columnSum g W)
          (columnSum e L) K m V U k hS hSng hSP hRows hFirst hFrame
          hC hVK hD4 hZero4 hOne4 hTwo4 hThree4 hFour4
          (by omega) hHalf hHighE hm5
        refine ⟨hRoom, ?_⟩
        intro hA4
        have hBalance4 : columnSum e L 4 + 9 =
            2 * columnSum x V 4 + backCarry (columnSum b U) U 5 :=
          hD4.emitted_balance
        have hBBit : backCarry (columnSum b U) U 5 ≤ 1 :=
          carry_bounded (columnSum b U) U hC.outgoing.source_admissible.2.2.1
            (U - 5) (by omega)
        have hE0 : columnSum e L 4 = 0 := by omega
        have hE0j : columnSum e L j = 0 := by simpa only [hj4] using hE0
        have hE5 : columnSum e L 5 = 0 := by
          simpa only [hj4, Nat.reduceAdd] using hZeroFollow hE0j
        have hNext := hZero4 hE0
        have hZeroRow := small_z_low_three_zero_first_high
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) (columnSum b U) (columnSum g W)
          (columnSum e L) K m V U hS hSng hSP hRows hFirst hFrame hNext hm5
        exact ⟨hE0, hE5, hNext, hZeroRow⟩

#print axioms SameRetainedSmallZR3CentreRoom
#print axioms same_supplied_small_z_low_r3_centre_room

/-- The SAME zero-output m5 witness rises at source column6, exactly at
its retained reverse entry before the original high endpoint. -/
def SameRetainedSmallZR3SourceSix (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 →
              13 ≤ K ∧
              (columnSum x V 4 = 4 →
                columnSum e L 4 = 0 ∧ columnSum e L 5 = 0 ∧
                ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
                  (columnSum e L) V U 4 ∧
                (13 ≤ K ∧ (columnSum u J) 5 = 6 ∧ (columnSum v J) 5 = 13 ∧ (columnSum w K) 5 = 7 ∧ (columnSum z R) 5 = 16 ∧
      (columnSum y M) 5 = 14 ∧ (columnSum x V) 5 = 9 ∧
      carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
      carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 6 = 1 ∧
      carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 ≤ 1 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 1 ∧
      carry (columnSum y M) 6 = 1 ∧ backCarry (columnSum y M) (K + 1) 6 = 0)))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → columnSum x V 4 = 4 →
              CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
                (columnSum e L) V U ∧
              6 < k ∧ 10 ≤ columnSum e L k ∧
              row3 (columnSum e L) (U + 1) k ≤ 9 ∧
              ((columnSum u J) 4 = 2 ∧ (columnSum u J) 5 = 6 ∧
      (∀ i, 4 ≤ i → i < 6 → (columnSum u J) i ≤ 9) ∧
      15 ≤ (columnSum u J) 6 ∧ (columnSum u J) 6 ≤ 18 ∧ carry (columnSum u J) 6 = 0 ∧ carry (columnSum u J) 7 = 1 ∧
      backCarry (columnSum u J) K 6 = 1 ∧
      (columnSum v J) 6 + 20 = 2 * (columnSum u J) 6 + backCarry (columnSum u J) K 7 ∧
      10 ≤ (columnSum v J) 6 ∧ (columnSum v J) 6 ≤ 17 ∧ carry (columnSum v J) 7 = 1 ∧
      (columnSum w K) 6 + 19 = 2 * (columnSum v J) 6 + backCarry (columnSum v J) K 7 ∧
      1 ≤ (columnSum w K) 6 ∧ (columnSum w K) 6 ≤ 16) ∧
              ReverseNineCut (columnSum x V) (columnSum b U) (columnSum g W) V U 6 ∧
              ∃ s, 6 ≤ s ∧ s < k ∧
                ReverseContinuationForm (columnSum x V) (columnSum b U)
                  (columnSum g W) (columnSum e L) V U s k ∧
                (∀ i, 2 ≤ i → i < s → columnSum e L i = 0) ∧
                (∀ i, 6 ≤ i → i < s →
                  columnSum x V i = 9 ∧ columnSum b U i = 9 ∧
                  columnSum g W i = 9 ∧ columnSum e L i = 0 ∧
                  ReverseNineCut (columnSum x V) (columnSum b U)
                    (columnSum g W) V U i))

theorem same_supplied_small_z_low_r3_source_six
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
    (    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZR3SourceSix t L W U V R M e g b x z y := by

  have hOld := same_supplied_small_z_low_r3_centre_room
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hC := r3_actual_rows_from_ports t L W U V d e g b x
    hF hb hwidth hcolumns hmodes hx hXB h0 hp.1.1.1 hp.1.1.2.2.1
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZeroThird
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · have hSupplied := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZeroThird
    rcases hSupplied with hOtherOrder | hSupplied
    · exact False.elim (hOrder hOtherOrder)
    · apply Or.inr
      obtain ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh,
        hLow, hR3, hCentre, hRoom⟩ := hSupplied
      refine ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh,
        hLow, hR3, hCentre, hRoom, ?_⟩
      intro hSmall hLowSource hr3 hj4 hm5 hA4
      have hZero := (hRoom hSmall hLowSource hr3 hj4 hm5).2 hA4
      rcases hZero with ⟨hE4, hE5, hNext, _hZeroRow⟩
      have hNear := hR3 hSmall hLowSource hr3
      rcases hNear with hj3 | ⟨_hj4, hFrame, _hFifth, _hFollowing⟩
      · omega
      · rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
          _hv, _hVW, _hVMap, hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
        have hJK : J = K := hVPrefix.width
        have hS : Admissible K (columnSum u J) := by
          simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hu
        have hSng : carry (columnSum u J) K = 0 := by
          simpa only [hJK] using hng
        have hSP : ∀ i, i < K →
            nextColumns (columnSum u J) K i = columnSum v J i := by
          intro i hi
          have h := hMap.columns i (by omega)
          simpa only [hJK] using h
        have hRise := small_z_low_three_zero_source_rises_at_six
          (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
          (columnSum y M) (columnSum x V) (columnSum b U) (columnSum g W)
          (columnSum e L) K m V U hS hSng hSP hRows hFirst hFrame hNext hm5
        have hReverse : ReverseNineCut (columnSum x V) (columnSum b U)
            (columnSum g W) V U 6 := by
          simpa only [Nat.reduceAdd] using hNext.reverse_entry hE5
        rcases hTail with ⟨_hj, _hjU, _hRoom, _hBband, _hEband, _hCut, _hExit,
          _hjk, hkU, _hHalf, hHighE, _hAband, _hAcut, _hAlo, _hAupper,
          _hAnextLow, _hBvalue, _hBalance, _hEvalue, _hLowCut, _hOldLowBand,
          _hGuard, _hNotSix, _hNotSeven, _hFour, _hZero, _hOne, _hTwo, _hThree,
          _hZeroFollow, hReverseTail⟩
        have hE0j : columnSum e L j = 0 := by simpa only [hj4] using hE4
        obtain ⟨s, hs, hsk, hForm, hLowBand, hBand⟩ := hReverseTail hE0j
        have hs6 : 6 ≤ s := by omega
        have hBand6 : ∀ i, 6 ≤ i → i < s →
            columnSum x V i = 9 ∧ columnSum b U i = 9 ∧
            columnSum g W i = 9 ∧ columnSum e L i = 0 ∧
            ReverseNineCut (columnSum x V) (columnSum b U)
              (columnSum g W) V U i := by
          simpa only [hj4, Nat.reduceAdd] using hBand
        exact ⟨hC, by omega, hHighE, hC.final_low.whole_low k hkU,
          hRise, hReverse, s, hs6, hsk, hForm, hLowBand, hBand6⟩

#print axioms SameRetainedSmallZR3SourceSix
#print axioms same_supplied_small_z_low_r3_source_six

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

/-- The complete prior SAME witness is retained. Its actual two-step
ancestry excludes the low-source r = 3 branch, independently of the
old j3, j4, m5 and Q4 = 18 subcases. -/
def SameRetainedSmallZR3TwoStepExclusion (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 →
              13 ≤ K ∧
              (columnSum x V 4 = 4 →
                columnSum e L 4 = 0 ∧ columnSum e L 5 = 0 ∧
                ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
                  (columnSum e L) V U 4 ∧
                (13 ≤ K ∧ (columnSum u J) 5 = 6 ∧ (columnSum v J) 5 = 13 ∧ (columnSum w K) 5 = 7 ∧ (columnSum z R) 5 = 16 ∧
      (columnSum y M) 5 = 14 ∧ (columnSum x V) 5 = 9 ∧
      carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
      carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 6 = 1 ∧
      carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 ≤ 1 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 1 ∧
      carry (columnSum y M) 6 = 1 ∧ backCarry (columnSum y M) (K + 1) 6 = 0)))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → columnSum x V 4 = 4 →
              CoupledRows (columnSum x V) (columnSum b U) (columnSum g W)
                (columnSum e L) V U ∧
              6 < k ∧ 10 ≤ columnSum e L k ∧
              row3 (columnSum e L) (U + 1) k ≤ 9 ∧
              ((columnSum u J) 4 = 2 ∧ (columnSum u J) 5 = 6 ∧
      (∀ i, 4 ≤ i → i < 6 → (columnSum u J) i ≤ 9) ∧
      15 ≤ (columnSum u J) 6 ∧ (columnSum u J) 6 ≤ 18 ∧ carry (columnSum u J) 6 = 0 ∧ carry (columnSum u J) 7 = 1 ∧
      backCarry (columnSum u J) K 6 = 1 ∧
      (columnSum v J) 6 + 20 = 2 * (columnSum u J) 6 + backCarry (columnSum u J) K 7 ∧
      10 ≤ (columnSum v J) 6 ∧ (columnSum v J) 6 ≤ 17 ∧ carry (columnSum v J) 7 = 1 ∧
      (columnSum w K) 6 + 19 = 2 * (columnSum v J) 6 + backCarry (columnSum v J) K 7 ∧
      1 ≤ (columnSum w K) 6 ∧ (columnSum w K) 6 ≤ 16) ∧
              ReverseNineCut (columnSum x V) (columnSum b U) (columnSum g W) V U 6 ∧
              ∃ s, 6 ≤ s ∧ s < k ∧
                ReverseContinuationForm (columnSum x V) (columnSum b U)
                  (columnSum g W) (columnSum e L) V U s k ∧
                (∀ i, 2 ≤ i → i < s → columnSum e L i = 0) ∧
                (∀ i, 6 ≤ i → i < s →
                  columnSum x V i = 9 ∧ columnSum b U i = 9 ∧
                  columnSum g W i = 9 ∧ columnSum e L i = 0 ∧
                  ReverseNineCut (columnSum x V) (columnSum b U)
                    (columnSum g W) V U i))
          ∧ (13 ≤ t ∧ 8 ≤ columnSum u J 3 ∧
            (columnSum u J r ≤ 4 → r ≠ 3))

theorem same_supplied_small_z_low_r3_two_step_exclusion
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
    ((    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZR3SourceSix t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3TwoStepExclusion t L W U V R M e g b x z y := by

  have hOld := same_supplied_small_z_low_r3_source_six
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZeroThird
  by_cases hOrder : m ≤ j
  · exact Or.inl hOrder
  · have hSupplied := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZeroThird
    rcases hSupplied with hOtherOrder | hSupplied
    · exact False.elim (hOrder hOtherOrder)
    · apply Or.inr
      obtain ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh,
        hLow, hR3, hCentre, hRoom, hSix⟩ := hSupplied
      refine ⟨u, hu, hMap, hng, hports, r, hClassified, hLarge, hHigh,
        hLow, hR3, hCentre, hRoom, hSix, ?_⟩
      rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
        _hv, _hVW, _hVMap, hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
      have hJK : J = K := hVPrefix.width
      have hStart : 3 ≤ m := hFirst.start
      have hHalf : 2 * m < K := hFirst.half
      have hJ5 : 5 ≤ J := by omega
      have hBound := actual_three_four_ten_source_lower t J u hu hJ5
        hports.outer hports.second hports.third
      refine ⟨hBound.1, hBound.2, ?_⟩
      intro hLowSource hr3
      have hSourceLower := hBound.2
      rw [hr3] at hLowSource
      omega

#print axioms SameRetainedSmallZR3TwoStepExclusion
#print axioms same_supplied_small_z_low_r3_two_step_exclusion


/-- The existing first-reset contract excludes every source value
compatible with the actual two-predecessor lower bound. This is the
SAME original zero-third tuple; the entire preceding result remains first.
The order is a conclusion, not a caller premise. -/
def SameRetainedZeroThirdOrderFromTwoPredecessors (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j

theorem same_supplied_zero_third_order_from_two_predecessors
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
    (((    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZR3SourceSix t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3TwoStepExclusion t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdOrderFromTwoPredecessors t L W U V R M e g b x z y := by

  have hOld := same_supplied_small_z_low_r3_two_step_exclusion
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  by_cases hOrder : m ≤ j
  · exact hOrder
  · have hBad : j < m := by omega
    have hSupplied := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero
    rcases hSupplied with hOtherOrder | hSupplied
    · exact False.elim (hOrder hOtherOrder)
    · obtain ⟨u, hu, hMap, hng, hports, _r, _hClassified, _hLarge, _hHigh,
        _hLow, _hR3, _hCentre, _hRoom, _hSix, hTwoStep⟩ := hSupplied
      rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, hZ9,
        _hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
      have hJK : J = K := hVPrefix.width
      have hRK : R = K + 1 := by
        rcases hWPrefix with hng0 | hg
        · have hc := hng0.2.1
          omega
        · exact hg.1
      have hRM : R = M := hp.2.1
      have hMK : M = K + 1 := by omega
      have hInitial :
          backCarry (columnSum v J) K 3 = 0 ∧
          carry (columnSum w K) 3 = 0 ∧
          backCarry (columnSum w K) K 2 = 0 := by
        rcases hCoupled with hz0 | hz9
        · rcases hz0 with ⟨_hK6, _hQ2, _hP2, _hPlow, hPback,
            _hw2, _hwh2, hQlow, hQback, _hQinner, _hz2, _hzh2⟩
          refine ⟨?_, hQlow, hQback⟩
          simpa only [backCarry, hJK] using hPback
        · have hQ9 := hz9.2.1
          omega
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
        hInitial.1 hZero hInitial.2.1 hInitial.2.2
        hSelected.2.1 hZb hYlow hYb hj hBand hAupper hBad
      have hUpperSource : columnSum u J 3 ≤ 4 := hReset.1
      have hLowerSource : 8 ≤ columnSum u J 3 := hTwoStep.2.1
      omega

#print axioms SameRetainedZeroThirdOrderFromTwoPredecessors
#print axioms same_supplied_zero_third_order_from_two_predecessors


end Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual
