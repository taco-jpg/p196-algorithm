import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore.three_step_fixed_nine_source_restriction; full explicit outer arguments: 20
example (T q r S : Nat → Nat) (M N H K : Nat)
    (hT : Admissible M T)
    (hN : nextWidth T M = N)
    (hTQ : ∀ i, i < N → nextColumns T M i = q i)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK9 : 9 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (h2 : S 2 = 10) (h3 : S 3 = 9) :
    M = N ∧ N = H ∧ H + 1 = K ∧
      carry T M = 0 ∧ carry q N = 0 ∧ carry r H = 1 ∧
      T 0 = 3 ∧ (T 1 = 0 ∨ T 1 = 2) ∧
      q 0 = 6 ∧
      (q 1 = 0 ∨ (q 1 = 5 ∧ q 2 = 9 ∧ (q 3 = 0 ∨ q 3 = 4))) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore.three_step_fixed_nine_source_restriction T q r S M N H K hT hN hTQ hH hQR hK hRS hK9 h0 h1 h2 h3

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore.three_step_fixed_nine_source_restriction
