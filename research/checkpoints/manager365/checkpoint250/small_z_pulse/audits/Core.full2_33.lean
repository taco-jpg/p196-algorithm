import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore

set_option autoImplicit false
set_option Elab.async false

example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore.SmallZPulseRefinement S P Q Z Y A K m j r ↔
    (SmallZHighSourceRefinement S P Q Z Y A K m j r ∧
  ∃ q, FirstSourceReignition S P K r q ∧
    ((r = 4 ∧ q = 4) ∨
      (6 ≤ r ∧ q + 2 ≤ r ∧
        ReignitionRefinement S P Q Z Y A K m j r q ∧
        SourcePulseAlternative S P K r q))) := Iff.rfl

example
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
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore.small_z_high_source_pulse S P Q Z Y A K m j r hS hNG hSP hReset hThird hStart hRows hFirst hInitial hBand hClass hSmall hHigh

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore.SmallZPulseRefinement
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore.small_z_high_source_pulse
