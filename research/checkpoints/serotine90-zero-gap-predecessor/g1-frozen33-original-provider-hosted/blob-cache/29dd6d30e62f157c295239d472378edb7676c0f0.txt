import P196.Direct196Nongrowth.Earlier000OneSixFourIncoming

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 4) :
    carry q L = 1 ∧ nextWidth q L = L+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (L-1) = 1 ∧ carry q (L-2) = 0 ∧ carry q (L-3) = 0 := by
  exact P196.Direct196Nongrowth.Earlier000OneSixFourIncoming.one_six_four_predecessor
    q L ha hL h0 h1 h2

#print axioms P196.Direct196Nongrowth.Earlier000OneSixFourIncoming.one_six_four_predecessor
