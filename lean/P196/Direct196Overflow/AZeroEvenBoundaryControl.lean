import P196.Direct196Overflow.ZeroGapAFirstHit

/-!
A fixed ordinary-integer control for the next even A boundary.
This is not an orbit196 membership claim. In particular its later
palindrome is not its first palindrome: the intermediate F row is
already palindromic. These original-definition checks document why
a mere surviving local boundary profile cannot be a first-hit witness.
-/
namespace Direct196Overflow.AZeroEvenBoundaryControl
open Lychrel196
set_option autoImplicit false
set_option Elab.async false

def seed : Nat := 8555555800084444448

theorem exact_control_steps :
    step seed = 17000000600170000006 ∧
    step 17000000600170000006 = 77000007700770000077 ∧
    step 77000007700770000077 = 154000015401540000154 ∧
    step 154000015401540000154 = 605000060506050000605 ∧
    step 605000060506050000605 = 1111000111111110001111 := by
  decide +kernel

theorem earlier_palindrome_control :
    ¬ Palindrome seed ∧
    ¬ Palindrome (orbit seed 1) ∧
    Palindrome (orbit seed 2) ∧
    ¬ Palindrome (orbit seed 3) ∧
    ¬ Palindrome (orbit seed 4) ∧
    Palindrome (orbit seed 5) := by
  decide +kernel

#print axioms exact_control_steps
#print axioms earlier_palindrome_control
end Direct196Overflow.AZeroEvenBoundaryControl
