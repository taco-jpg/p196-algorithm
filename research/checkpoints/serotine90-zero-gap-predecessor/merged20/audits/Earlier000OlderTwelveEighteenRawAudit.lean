import P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw
set_option autoImplicit false
example (q : Nat → Nat) (L epsilon theta : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hepsilon : epsilon ≤ 1) (htheta : theta ≤ 1)
    (h0 : nextColumns q L 0 = 12)
    (h1 : nextColumns q L 1 = 18)
    (h2 : nextColumns q L 2 = 6+9*epsilon)
    (h3 : nextColumns q L 3 = 3+9*theta) :
    carry q L = 0 ∧ nextWidth q L = L ∧
      q 0 = 6 ∧ q 1 = 9 ∧ q 2 = 3+4*epsilon ∧
      q 3 = 1+5*theta+10*epsilon ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
      carry q 4 = epsilon ∧
      carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧
      carry q (L-3) = epsilon ∧ carry q (L-4) = 1-theta :=
  twelve_eighteen_six_fourth_inverse q L epsilon theta ha hL hepsilon htheta h0 h1 h2 h3
#print axioms P196.Direct196Nongrowth.Earlier000OlderTwelveEighteenRaw.twelve_eighteen_six_fourth_inverse
