import P196.Direct196Nongrowth.KFourUnitFourIncomingActual

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourIncomingActual

set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (b : Nat → Nat) (hk : 0 < k)
    (hb : Canonical (orbit 196 k) b W)
    (h0 : columnSum b W 0 = 5) (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9) (hUnit : b 0 = 4) :
    ∃ (x : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k - 1)) x L ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      W = L + 1 ∧ 3 ≤ L ∧
    carry (columnSum x L) L = 1 ∧
    columnSum x L 0 = 14 ∧ columnSum x L 1 = 9 ∧ columnSum x L 2 = 9 ∧
    carry (columnSum x L) 1 = 1 ∧ carry (columnSum x L) 2 = 1 ∧
    carry (columnSum x L) 3 = 1 ∧
    carry (columnSum x L) (L - 1) = 0 ∧
    carry (columnSum x L) (L - 2) = 0 ∧
    carry (columnSum x L) (L - 3) = 0 ∧
    b (W - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (W - 2) = 4 ∧ b (W - 3) = 9 ∧ b (W - 4) = 9 := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingActual.actual_clock_unit_four_predecessor k W b hk hb h0 h1 h2 hUnit

#print axioms Direct196Nongrowth.KFourUnitFourIncomingActual.actual_clock_unit_four_predecessor

example
    (t : Nat) (ht : 110 ≤ t)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) := by
  exact @Direct196Nongrowth.KFourUnitFourIncomingActual.original_previous_not_palindrome_after_three t ht hfirst

#print axioms Direct196Nongrowth.KFourUnitFourIncomingActual.original_previous_not_palindrome_after_three

