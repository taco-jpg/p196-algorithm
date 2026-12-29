import P196.Direct196Nongrowth.Earlier000S12DelayedLower
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12DelayedLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

example
    (e : Nat → Nat) (K a : Nat)
    (he : Admissible K e) (hK : 4 ≤ K)
    (hGrow : carry e K = 1)
    (hThird : e 2 = 3 + 3 * a + 9 * carry e (K - 2)) :
    2 + 3 * a ≤ nextColumns e K 3 := by
  exact s12_older_growing_fourth_lower e K a he hK hGrow hThird

example
    (r c : Nat → Nat) (L a : Nat)
    (hCases : ((r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)))
    (hLower : 2 + 3 * a ≤ c 3) :
    a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 := by
  exact s12_select_nines_from_lower r c L a hCases hLower

#print axioms s12_older_growing_fourth_lower
#print axioms s12_select_nines_from_lower
