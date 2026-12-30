import P196.Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

-- Full public proposition; all 9 explicit inputs.
example
    (k W : Nat) (b : Nat → Nat) (hk : 3 ≤ k)
    (hb : Canonical (orbit 196 k) b W)
    (h0 : columnSum b W 0 = 5)
    (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9)
    (hunit : b 0 = 2) :
    ∃ (a : Nat → Nat) (H : Nat),
      Canonical (orbit 196 (k - 1)) a H ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits a b H W ∧ H = W ∧ 4 ≤ H ∧
      carry (columnSum a H) H = 0 ∧
      (columnSum a H 0 = 2 ∧ columnSum a H 1 = 12 ∧ columnSum a H 2 = 9 ∧
        carry (columnSum a H) 1 = 0 ∧ carry (columnSum a H) 2 = 1 ∧
        carry (columnSum a H) 3 = 1 ∧
        carry (columnSum a H) (H - 1) = 1 ∧
        carry (columnSum a H) (H - 2) = 0 ∧
        carry (columnSum a H) (H - 3) = 0 ∧
        b 1 = 2 ∧ b 2 = 0 ∧ b (W - 1) = 3 ∧
        b (W - 2) = 2 ∧ b (W - 3) = 9) ∧
      (columnSum a H 3 ≤ 9 ∧ carry (columnSum a H) (H - 4) ≤ 1 ∧
        ((columnSum a H 3 ≤ 8 ∧ carry (columnSum a H) 4 = 0 ∧
            b 3 = columnSum a H 3 + 1 ∧
            b (W - 4) = columnSum a H 3 + carry (columnSum a H) (H - 4) ∧
            columnSum b W 3 = 2 * columnSum a H 3 + 1 +
              carry (columnSum a H) (H - 4)) ∨
         (columnSum a H 3 = 9 ∧ carry (columnSum a H) 4 = 1 ∧
            carry (columnSum a H) (H - 4) = 0 ∧
            b 3 = 0 ∧ b (W - 4) = 9 ∧ columnSum b W 3 = 9))) := by
  exact Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore.actual_five_four_nine_unit_two_incoming k W b hk hb h0 h1 h2 hunit

#print axioms Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore.actual_five_four_nine_unit_two_incoming
