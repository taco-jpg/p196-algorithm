import P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 7 ≤ L)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 11)
    (h3 : nextColumns q L 3 = 15)
    (h4 : nextColumns q L 4 = 6)
    (h5 : nextColumns q L 5 = 6)
    (h6 : nextColumns q L 6 = 0) : False :=
  no_output_prefix_two_thirteen_eleven_fifteen_six_six_zero
    q L ha hL h0 h1 h2 h3 h4 h5 h6

#print axioms P196.Direct196Nongrowth.Earlier000TwoThirteenElevenSevenColumnObstruction.no_output_prefix_two_thirteen_eleven_fifteen_six_six_zero
