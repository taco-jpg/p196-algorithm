import P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical
set_option autoImplicit false

example (r c : Nat → Nat) (L : Nat)
    (haR : Admissible L r) (haC : Admissible L c) (hL : 6 ≤ L)
    (hFlatC : carry c L = 0)
    (hMap : ∀ i, i < L → nextColumns c L i = r i)
    (hLowR5 : carry r 5 = 0) (hLowC5 : carry c 5 = 0)
    (hBackR5 : carry r (L - 5) = 0)
    (hBackC5 : carry c (L - 5) = 0) :
    c 5 ≤ 4 ∧ r 5 ≤ 9 ∧
    r 5 = 2 * c 5 + carry c (L - 6) ∧
    r 5 + carry r (L - 6) ≤ 9 ∧
    2 * c 5 + carry c (L - 6) + carry r (L - 6) ≤ 9 ∧
    carry c 6 = 0 ∧ carry r 6 = 0 :=
  nongrowing_sixth_zero_reverse_bound r c L haR haC hL hFlatC hMap
    hLowR5 hLowC5 hBackR5 hBackC5

#print axioms P196.Direct196Nongrowth.Earlier000S12FifteenSixthPhysical.nongrowing_sixth_zero_reverse_bound
