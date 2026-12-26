import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroTwoIncomingNongrowth

set_option autoImplicit false

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L) (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 9)
    (h4 : nextColumns q L 4 = 0) :
    q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 10 ∧ q 3 = 4 ∧ q 4 = 0 := by
  exact nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero q L hq hL hNG h0 h1 h2 h3 h4

example
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 5 ≤ L) (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 2)
    (h2 : nextColumns q L 2 = 10)
    (h3 : nextColumns q L 3 = 4)
    (h4 : nextColumns q L 4 = 0) :
    False := by
  exact nongrowing_five_two_ten_four_zero_impossible q L hq hL hNG h0 h1 h2 h3 h4

#print axioms nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero
#print axioms nongrowing_five_two_ten_four_zero_impossible
