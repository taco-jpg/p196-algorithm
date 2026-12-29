import P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth
set_option autoImplicit false
example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (ho : carry q L = 1)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 3)
    (h3 : nextColumns q L 3 = 6) :
    5 ≤ nextColumns q L 4 :=
  growing_six_nine_three_six_fifth_ge_five q L ha hL ho h0 h1 h2 h3
#print axioms P196.Direct196Nongrowth.Earlier000OlderSixNineThreeSixFifth.growing_six_nine_three_six_fifth_ge_five
