import P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore

open DecimalDigits FoldedDecimal DecimalZeroGap

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.image_outer_one_second_le_ten; all 4 explicit inputs
example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (h0 : nextColumns q N 0 = 1) :
    nextColumns q N 1 ≤ 10 := by
  exact Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.image_outer_one_second_le_ten q N hq h0

-- Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.two_step_three_four_ten_source_lower; all 15 explicit inputs
example
    (q r s : Nat → Nat) (N H J : Nat)
    (hq : Admissible N q)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hJ : nextWidth r H = J)
    (hRS : ∀ i, i < J → nextColumns r H i = s i)
    (hJ5 : 5 ≤ J)
    (h0 : s 0 = 3) (h1 : s 1 = 4) (h2 : s 2 = 10) :
    carry r H = 1 ∧ 8 ≤ s 3 := by
  exact Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.two_step_three_four_ten_source_lower q r s N H J hq hH hQR hJ hRS hJ5 h0 h1 h2

#print axioms Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.image_outer_one_second_le_ten
#print axioms Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.two_step_three_four_ten_source_lower
