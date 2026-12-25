import P196.Direct196Overflow.FirstHitTwoTailFrontier
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Overflow.FirstHitTwoTailFrontier
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t L : Nat) (d : Nat → Nat) (_ht : 105 ≤ t)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (_hpal : Palindrome (orbit 196 (t + 1))),
    TwoTailFrontier t L d :=
  @FirstHitTwoTailFrontier.actual_first_hit_overflow_two_tail_frontier

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (_hpal : Palindrome (orbit 196 (t + 1))),
    TwoTailFrontier t L d :=
  @FirstHitTwoTailFrontier.actual_first_hit_overflow_two_tail_frontier_all_times

#print axioms FirstHitTwoTailFrontier.actual_first_hit_overflow_two_tail_frontier
#print axioms FirstHitTwoTailFrontier.actual_first_hit_overflow_two_tail_frontier_all_times
