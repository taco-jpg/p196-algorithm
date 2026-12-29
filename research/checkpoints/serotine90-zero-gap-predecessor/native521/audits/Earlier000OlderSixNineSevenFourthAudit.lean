import P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth
set_option autoImplicit false
example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (ho : carry q L = 1)
    (h0 : nextColumns q L 0 = 6)
    (h1 : nextColumns q L 1 = 9)
    (h2 : nextColumns q L 2 = 7) :
    nextColumns q L 3 ≤ 14 :=
  growing_six_nine_seven_fourth_le_fourteen q L ha hL ho h0 h1 h2
#print axioms P196.Direct196Nongrowth.Earlier000OlderSixNineSevenFourth.growing_six_nine_seven_fourth_le_fourteen
