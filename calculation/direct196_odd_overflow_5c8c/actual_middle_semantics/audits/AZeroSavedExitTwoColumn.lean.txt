import P196.Direct196Overflow.AZeroSavedExitTwoColumn
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailForcing
open Direct196Overflow.AZeroLowCarryPropagation
open Direct196Overflow.AZeroSavedExitTwoColumn
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : ExitFamily s) (_hb : a 10 = 0 ∨ a 10 = 11), (a 10 = 0 ∧ ZeroAfter t) ∨ (a 10 = 11 ∧ ElevenAfter t) :=
  @Direct196Overflow.AZeroSavedExitTwoColumn.exit_next_port_cases

example : ∀
    (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_ht' : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_he' : ∀ r, 1 ≤ r → r < 9 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : ExitFamily s) (_hb : a 10 = 0 ∨ a 10 = 11), False :=
  @Direct196Overflow.AZeroSavedExitTwoColumn.exit_two_columns_impossible

#print axioms Direct196Overflow.AZeroSavedExitTwoColumn.exit_next_port_cases
#print axioms Direct196Overflow.AZeroSavedExitTwoColumn.exit_two_columns_impossible

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hr : (s 0).overflow = 1)
    (_hd : 7 ≤ (s 0).delay.toNat)
    (_hp : Port (s 1) 1 1 0 1)
    (_hTail : TailFamily s)
    (_hb : a 10 = 0 ∨ a 10 = 11), False :=
  @Direct196Overflow.AZeroSavedExitTwoColumn.root_delay_one_column_impossible

#print axioms Direct196Overflow.AZeroSavedExitTwoColumn.root_delay_one_column_impossible
