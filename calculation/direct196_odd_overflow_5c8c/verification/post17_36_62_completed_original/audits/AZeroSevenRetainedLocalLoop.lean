import P196.Direct196Overflow.AZeroSevenRetainedLocalLoop
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighIResetSevenContinuation
set_option autoImplicit false
set_option Elab.async false

example :
    ∃ (s : Nat → Nat → State) (a : Nat → Nat → Nat),
    SevenRetained (s 0) ∧
    (∀ j r, 1 ≤ r → r < 10 →
      Transition (s j r) (a j r) (s (j+1) r)) ∧
    (∀ j r, 1 ≤ r → r < 10 →
      emit (s j r) (a j r) (s (j+1) r).high = a j (r+1)) ∧
    (∀ j, a j 10 = 0 ∨ a j 10 = 11) ∧
    (∀ j, 6 ≤ j → s (j+2) = s j ∧ a (j+2) = a j) :=
  @Direct196Overflow.AZeroSevenRetainedLocalLoop.seven_retained_has_periodic_local_binary_continuation

#print axioms Direct196Overflow.AZeroSevenRetainedLocalLoop.seven_retained_has_periodic_local_binary_continuation
