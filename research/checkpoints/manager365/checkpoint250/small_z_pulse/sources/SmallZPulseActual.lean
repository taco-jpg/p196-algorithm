import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore

/-!
Additive original29 attachment. The complete small-Z parent remains
literal as the left conjunct. The source, first Y-high and first source
reignition are the SAME witnesses in the new small-Z/pulse refinement.
Existing large-Z implications and every old conclusion remain.
SOURCE_ONLY_UNCOMPILED. No original existence/order claim is added.
-/

namespace Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseActual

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

set_option autoImplicit false
set_option Elab.async false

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

def SameRetainedSmallZPulse (t L W U V R M : Nat)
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
              (columnSum x V) K m j r)

theorem same_supplied_small_z_pulse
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
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y := by
  have hOld := same_supplied_small_z_source
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  have hResidual := hOld.1.1.1.2 w K v J m j k hKeep hRows hFirst hTail hZero
  rcases hResidual with hOrder | hResidual
  · exact Or.inl hOrder
  · apply Or.inr
    obtain ⟨hBad, _ht, u, hu, _hstep, hMap, hng, hports, _hNot,
      _hEq, hReset, _hBandEq, _hCut, _hSources, _hMixed⟩ := hResidual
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
      _hjk, _hkU, _hHalf, _hHighE, hAband, _hAcut, hAlo, hAupper, _hRest⟩
    have hBand : ∀ i, 3 ≤ i → i < j → columnSum x V i = 9 := by
      intro i hi hij
      exact (hAband i hi hij).1
    have hPrefixInitial :
        PrefixInitial (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) K 3 := by
      refine ⟨?_, hInitial.1, hInitial.2.1, hSelected.2.1, hZb, hYlow, hYb⟩
      simpa only [Nat.reduceSub] using hZero
    obtain ⟨r, hClassified⟩ := first_y_high_source_classification
      (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K m j hS hSng hSP hReset.2.1
      hRows hFirst hPrefixInitial hj hBand hAlo hAupper hBad
    refine ⟨u, hu, hMap, hng, hports, r, hClassified, ?_, ?_⟩
    · intro hLarge
      have hStart : columnSum v J 3 =
          2 * columnSum u J 3 + 1 + backCarry (columnSum u J) K 4 := by
        simpa only [hJK] using hReset.2.2.1
      exact reignition_for_large_z_exit
        (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K m j r
        hS hSng hSP hReset.2.1 hStart hRows hFirst hPrefixInitial hBand
        hClassified hLarge
    · intro hSmall hHigh
      have hStart : columnSum v J 3 =
          2 * columnSum u J 3 + 1 + backCarry (columnSum u J) K 4 := by
        simpa only [hJK] using hReset.2.2.1
      exact small_z_high_source_pulse
        (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
        (columnSum y M) (columnSum x V) K m j r
        hS hSng hSP hReset.2.1 hReset.1 hStart hRows hFirst
        hPrefixInitial hBand hClassified hSmall hHigh

#print axioms SameRetainedSmallZPulse
#print axioms same_supplied_small_z_pulse

end Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseActual
