import P196.Direct196Nongrowth.GroupThreeHighOlderFollowing

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (c b f : Nat → Nat) (N : Nat)
    (hc : Admissible N c) (hb : Admissible N b) (hRoom : 9 ≤ N)
    (hCZero : carry c N = 0) (hBZero : carry b N = 0)
    (hCB : nextColumns c N 8 = b 8)
    (hBF : nextColumns b N 8 = f 8)
    (hCLow : carry c 8 = 0) (hBLow : carry b 8 = 1)
    (hExit : f 7 = 14 + 2 * backCarry c N 8 + backCarry b N 8)  : ((f 7 = 14 ∨ f 7 = 16) → 1 ≤ f 8) ∧
    (f 7 = 17 → f 8 ≤ 16) := by
  exact P196.Direct196Nongrowth.GroupThreeHighOlderFollowing.high_exit_older_following_bounds c b f N hc hb hRoom hCZero hBZero hCB hBF hCLow hBLow hExit

#print axioms P196.Direct196Nongrowth.GroupThreeHighOlderFollowing.high_exit_older_following_bounds
