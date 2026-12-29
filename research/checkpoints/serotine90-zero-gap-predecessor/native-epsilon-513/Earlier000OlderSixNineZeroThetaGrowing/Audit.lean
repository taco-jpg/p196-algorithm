import P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing
set_option autoImplicit false

example
    (q : Nat → Nat) (L epsilon : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L) (hEpsilon : epsilon ≤ 1)
    (ho : carry q L = 1)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 3+4*epsilon)
    (h3 : nextColumns q L 3 = 1+10*epsilon)
    (h4 : nextColumns q L 4 = 10-epsilon) :
    q 0 = 15 ∧ carry q 1 = 1 ∧
  q 1 = 3+9*carry q (L-1) ∧ carry q 2 = carry q (L-1) ∧
  ((epsilon = 0 ∧
    q 2 = 9*carry q (L-2) ∧ carry q 3 = carry q (L-2) ∧
    carry q (L-2) ≤ carry q (L-1) ∧
    q 3 = 1+9*carry q (L-3) ∧ carry q 4 = carry q (L-3) ∧
    q 4 = 9+9*carry q (L-4) ∧ carry q 5 = carry q (L-4) ∧
    carry q (L-3) ≤ carry q (L-4) ∧
    (carry q (L-4) = 0 → carry q (L-5) = 0)) ∨
   (epsilon = 1 ∧
    q 2 = 4+9*carry q (L-2) ∧ carry q 3 = carry q (L-2) ∧
    q 3 = 7+9*carry q (L-3) ∧ carry q 4 = carry q (L-3) ∧
    q 4 = 2+9*carry q (L-4) ∧ carry q 5 = carry q (L-4))) :=
  growing_six_nine_zero_theta_ports q L epsilon ha hL hEpsilon ho h0 h1 h2 h3 h4


#print axioms P196.Direct196Nongrowth.Earlier000OlderSixNineZeroThetaGrowing.growing_six_nine_zero_theta_ports
