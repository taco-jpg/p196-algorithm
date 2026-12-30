import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

/-!
The complete bounded-pulse parent and all original29 inputs are retained.
Only the actual rows at a supplied first carry return and its successor
are added. The inherited large-Z attachment scope is unchanged here;
Root's separate small-Z composition is not duplicated.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore

def SameRetainedSourceReturn (t L W U V R M : Nat)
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
              (columnSum x V) K m j r q ∧
              (q < r → SourcePulseAlternative (columnSum u J) (columnSum v J) K r q) ∧
              (∀ c, q < c → c < r →
                carry (columnSum u J) c = 1 →
                carry (columnSum u J) (c + 1) = 0 →
                SourceReturnTransition (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M) K r c))

theorem same_supplied_source_return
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
    (((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSourcePulse t L W U V R M e g b x z y) ∧
    SameRetainedSourceReturn t L W U V R M e g b x z y := by
  have hOld := same_supplied_source_pulse
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  refine ⟨hOld, ?_⟩
  intro w K v J m j k hKeep hRows hFirst hTail hZero
  have hPrior := hOld.2 w K v J m j k hKeep hRows hFirst hTail hZero
  rcases hPrior with hOrder | hPrior
  · exact Or.inl hOrder
  · apply Or.inr
    obtain ⟨u, hu, hMap, hNG, hPorts, r, hClass, hRefine⟩ := hPrior
    rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
      _hv, _hVW, _hVMap, hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
    have hJK : J = K := hVPrefix.width
    have hS : Admissible K (columnSum u J) := by
      simpa only [hJK] using NormalizationBridge.canonical_admissible _ _ _ hu
    have hSng : carry (columnSum u J) K = 0 := by
      simpa only [hJK] using hNG
    have hSP : ∀ i, i < K →
        nextColumns (columnSum u J) K i = columnSum v J i := by
      intro i hi
      have hh := hMap.columns i (by omega)
      simpa only [hJK] using hh
    rcases hTail with ⟨_hj, _hjU, _hRoom, _hBband, _hEband, _hCut, _hExit,
      _hjk, _hkU, _hHalf, _hHighE, hAband, _hTailRest⟩
    have hBand : ∀ i, 3 ≤ i → i < j → columnSum x V i = 9 := by
      intro i hi hij
      exact (hAband i hi hij).1
    refine ⟨u, hu, hMap, hNG, hPorts, r, hClass, ?_⟩
    intro hLarge
    obtain ⟨q, hRe, hPulse⟩ := hRefine hLarge
    refine ⟨q, hRe, hPulse, ?_⟩
    intro c hqc hcr hLow hDrop
    exact carry_return_transition
      (columnSum u J) (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K m j r q c
      hS hSng hSP hRows hFirst hBand hRe hqc hcr hLow hDrop

#print axioms SameRetainedSourceReturn
#print axioms same_supplied_source_return

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual
