import P196.Direct196Overflow.AZeroBinaryTailFifteenCenter
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailTwoColumn
open Direct196Overflow.AZeroBinaryTailFifteenCenter
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → State) (_hp : FifteenFamily s)
    (_hR : Terminal (s 0) none)
    (_hP : Terminal (s 1) (terminalCenter (s 0) none)), False :=
  @Direct196Overflow.AZeroBinaryTailFifteenCenter.fifteen_even_R_terminal_impossible

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : FifteenFamily s) (_hbinary : a 10 = 0 ∨ a 10 = 11)
    (_hP : Terminal (t 1) none)
    (_hL : Terminal (t 2) (terminalCenter (t 1) none)), False :=
  @Direct196Overflow.AZeroBinaryTailFifteenCenter.fifteen_even_P_terminal_impossible

#print axioms Direct196Overflow.AZeroBinaryTailFifteenCenter.fifteen_even_R_terminal_impossible
#print axioms Direct196Overflow.AZeroBinaryTailFifteenCenter.fifteen_even_P_terminal_impossible
