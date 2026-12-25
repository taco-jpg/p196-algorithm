import P196.Direct196Overflow.AZeroBinaryTailSevenCenter
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailSevenCenter
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : SevenFamily s) (_hbinary : a 10 = 0 ∨ a 10 = 11)
    (_hR : Terminal (s 0) none)
    (_hRP : terminalCenter (s 0) none = some (a 1)), False :=
  @Direct196Overflow.AZeroBinaryTailSevenCenter.seven_even_R_terminal_impossible

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : SevenFamily s) (_hbinary : a 10 = 0 ∨ a 10 = 11)
    (_hP : Terminal (t 1) none)
    (_hL : Terminal (t 2) (terminalCenter (t 1) none))
    (_hK : Terminal (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none)))
    (_hJ : Terminal (t 4)
      (terminalCenter (t 3) (terminalCenter (t 2) (terminalCenter (t 1) none))))
    (_hI : Terminal (t 5)
      (terminalCenter (t 4) (terminalCenter (t 3)
        (terminalCenter (t 2) (terminalCenter (t 1) none))))), False :=
  @Direct196Overflow.AZeroBinaryTailSevenCenter.seven_even_P_terminal_impossible

#print axioms Direct196Overflow.AZeroBinaryTailSevenCenter.seven_even_R_terminal_impossible
#print axioms Direct196Overflow.AZeroBinaryTailSevenCenter.seven_even_P_terminal_impossible
