import P196.Direct196Overflow.AZeroTwoCaseFrontier
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow Direct196Overflow.AZeroTwoCaseFrontier
set_option autoImplicit false
set_option Elab.async false

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hfront : AZeroTenLayerActual.ThreeCaseFrontier t L d),
    TwoCaseFrontier t L d :=
  @AZeroTwoCaseFrontier.three_case_frontier_two_cases

example : ∀ (t L : Nat) (d : Nat → Nat) (_ht : 110 ≤ t)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hc : DecimalDigits.carry (columnSum d L) L = 1)
    (_hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (_hpal : Palindrome (orbit 196 (t+1))),
    TwoCaseFrontier t L d :=
  @AZeroTwoCaseFrontier.actual_first_hit_overflow_two_case_frontier

#print axioms Direct196Overflow.AZeroTwoCaseFrontier.three_case_frontier_two_cases
#print axioms Direct196Overflow.AZeroTwoCaseFrontier.actual_first_hit_overflow_two_case_frontier
