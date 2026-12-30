import P196.Direct196Nongrowth.KFourUnitFourOneTenAncestryCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.one_ten_image_source_lower; every explicit argument: 10
example
    (X R : Nat → Nat) (L D : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hD4 : 4 ≤ D) (h0 : R 0 = 1) (h1 : R 1 = 10) :
    carry X L = 1 ∧ L + 1 = D ∧ X 0 = 10 ∧ X 1 = 18 ∧
      carry X 1 = 1 ∧ carry X 2 = 1 ∧ backCarry X L 1 = 1 ∧
      8 ≤ R 2 := by
  exact Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.one_ten_image_source_lower X R L D hX hD hXR hD4 h0 h1

-- Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.five_step_fixed_nine_zero_impossible; every explicit argument: 29
example
    (X R T q r S : Nat → Nat) (L D M N H K : Nat)
    (hX : Admissible L X)
    (hD : nextWidth X L = D)
    (hXR : ∀ i, i < D → nextColumns X L i = R i)
    (hM : nextWidth R D = M)
    (hRT : ∀ i, i < M → nextColumns R D i = T i)
    (hN : nextWidth T M = N)
    (hTQ : ∀ i, i < N → nextColumns T M i = q i)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK9 : 9 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4)
    (h2 : S 2 = 10) (h3 : S 3 = 9)
    (hT1 : T 1 = 0) :
    False := by
  exact Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.five_step_fixed_nine_zero_impossible X R T q r S L D M N H K hX hD hXR hM hRT hN hTQ hH hQR hK hRS hK9 h0 h1 h2 h3 hT1

#print axioms Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.one_ten_image_source_lower
#print axioms Direct196Nongrowth.KFourUnitFourOneTenAncestryCore.five_step_fixed_nine_zero_impossible
