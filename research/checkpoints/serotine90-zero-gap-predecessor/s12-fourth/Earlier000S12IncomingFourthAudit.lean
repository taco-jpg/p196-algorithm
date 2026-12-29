import P196.Direct196Nongrowth.Earlier000S12IncomingFourth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12IncomingFourth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

example
    (r : Nat → Nat) (L a : Nat)
    (hr : Admissible L r) (hL : 4 ≤ L) (haBit : a ≤ 1)
    (h0 : nextColumns r L 0 = 14)
    (h1 : nextColumns r L 1 = 2 + 9 * a)
    (h2 : nextColumns r L 2 = 2)
    (h3 : nextColumns r L 3 = 9) :
    (carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0) ∧ ((r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0)) := by
  exact fourteen_two_nine_fourth_predecessor r L a hr hL haBit h0 h1 h2 h3

example
    (r c : Nat → Nat) (L a : Nat)
    (hr : Admissible L r) (hc : Admissible L c)
    (hL : 4 ≤ L) (haBit : a ≤ 1)
    (h0 : nextColumns r L 0 = 14)
    (h1 : nextColumns r L 1 = 2 + 9 * a)
    (h2 : nextColumns r L 2 = 2)
    (h3 : nextColumns r L 3 = 9)
    (hMap : ∀ i, i < L → nextColumns c L i = r i) :
    ((carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0) ∧ ((r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0))) ∧
    ((carry c L = 0 ∧ nextWidth c L = L ∧
   c 0 = 3 ∧ c 1 = 10 + 2 * a ∧
   carry c 1 = 0 ∧ carry c 2 = 1 ∧
   carry c (L - 1) = 1 ∧ carry c (L - 2) = 1) ∧
  (c 2 = 10 + 5 * a ∧ carry c (L - 3) = 0 ∧ carry c 3 = 1)) ∧ ((r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)) := by
  exact s12_two_older_fourth_profiles r c L a hr hc hL haBit h0 h1 h2 h3 hMap

#print axioms P196.Direct196Nongrowth.Earlier000S12IncomingFourth.fourteen_two_nine_fourth_predecessor
#print axioms P196.Direct196Nongrowth.Earlier000S12IncomingFourth.s12_two_older_fourth_profiles
