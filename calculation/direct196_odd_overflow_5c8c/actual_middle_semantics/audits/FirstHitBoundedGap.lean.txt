import P196.Direct196Overflow.FirstHitBoundedGap
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Overflow.FirstHitBoundedGap
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_ht : 110 ≤ t)
    (_hfront : FirstHitEarlierHistory.EarlierFrontier t L d),
    BoundedEarlierFrontier t L d :=
  @FirstHitBoundedGap.earlier_frontier_bounded

example : ∀ (t L : Nat) (d : Nat → Nat) (_ht : 110 ≤ t)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (_hpal : Palindrome (orbit 196 (t + 1))),
    BoundedEarlierFrontier t L d :=
  @FirstHitBoundedGap.actual_first_hit_overflow_bounded_frontier

#print axioms FirstHitBoundedGap.earlier_frontier_bounded
#print axioms FirstHitBoundedGap.actual_first_hit_overflow_bounded_frontier
