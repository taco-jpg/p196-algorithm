import P196.Direct196Overflow.AZeroLowGUpperSixFirstLow
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (v : Nat → Nat) (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hp : SixContinuation v s) (_hv : v 1 = 8)
    (_hH : (s 6).high = 0) (_hG : a 7 = 14), False :=
  @Direct196Overflow.AZeroLowGUpperSixFirstLow.first_arm_low_H_fourteen_impossible

#print axioms Direct196Overflow.AZeroLowGUpperSixFirstLow.first_arm_low_H_fourteen_impossible
