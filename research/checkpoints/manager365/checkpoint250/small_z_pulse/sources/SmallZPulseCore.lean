import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

/-!
The small-Z source gap and the five-column pulse concern the SAME q.
The exceptional r=q=4 boundary is retained. No renewed zero band,
global realization, ordering, or original196 conclusion is asserted.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore

set_option autoImplicit false
set_option Elab.async false

/-- The complete old refinement and one of its own first-reignition
witnesses, with the strict-gap witness refined through the SAME pulse. -/
def SmallZPulseRefinement
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) : Prop :=
  SmallZHighSourceRefinement S P Q Z Y A K m j r ∧
  ∃ q, FirstSourceReignition S P K r q ∧
    ((r = 4 ∧ q = 4) ∨
      (6 ≤ r ∧ q + 2 ≤ r ∧
        ReignitionRefinement S P Q Z Y A K m j r q ∧
        SourcePulseAlternative S P K r q))

/-- Compose the existing small-Z result with the supplied-q refinement
and pulse theorem; no new first witness is selected. -/
theorem small_z_high_source_pulse
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0) (hThird : S 3 ≤ 4)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) (hHigh : 10 ≤ S r) :
    SmallZPulseRefinement S P Q Z Y A K m j r := by
  have hRef := small_z_high_source_refinement S P Q Z Y A K m j r
    hS hNG hSP hReset hThird hFirst hClass hSmall hHigh
  refine ⟨hRef, ?_⟩
  obtain ⟨q, hRe, hGap⟩ := hRef.2.2.2.2.2.2
  refine ⟨q, hRe, ?_⟩
  rcases hGap with hBoundary | ⟨hr6, hqr2⟩
  · exact Or.inl hBoundary
  · have hqr : q < r := by omega
    have hFull := reignition_refinement_before_exit S P Q Z Y A K m j r q
      hS hNG hSP hStart hRows hFirst hInitial hBand hClass hRe hqr
    exact Or.inr ⟨hr6, hqr2, hFull,
      reignition_before_exit_returns S P Q Z Y A K m j r q
        hS hNG hSP hRows hFirst hFull hqr⟩

#print axioms SmallZPulseRefinement
#print axioms small_z_high_source_pulse

end Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore
