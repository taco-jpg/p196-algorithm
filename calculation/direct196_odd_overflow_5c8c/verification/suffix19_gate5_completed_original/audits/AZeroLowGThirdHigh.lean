import P196.Direct196Overflow.AZeroLowGThirdHigh
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdHigh
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_ht' : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he' : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : ThirdPorts s) (_hH : (s 6).high = 1)
    (_haBinary : a 10 = 0 ∨ a 10 = 11)
    (_hbBinary : b 10 = 0 ∨ b 10 = 11), False :=
  @Direct196Overflow.AZeroLowGThirdHigh.third_ports_high_H_two_columns_impossible

#print axioms Direct196Overflow.AZeroLowGThirdHigh.third_ports_high_H_two_columns_impossible
