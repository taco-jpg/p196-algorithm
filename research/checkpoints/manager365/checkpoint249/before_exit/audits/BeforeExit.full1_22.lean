import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_refinement_before_exit; full explicit arguments: 22
example
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hRe : FirstSourceReignition S P K r q) (hqrStrict : q < r)  :
  ReignitionRefinement S P Q Z Y A K m j r q := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_refinement_before_exit S P Q Z Y A K m j r q hS hNG hSP hStart hRows hFirst hInitial hBand hClass hRe hqrStrict

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore.reignition_refinement_before_exit
