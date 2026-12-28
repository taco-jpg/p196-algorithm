import P196.W20ScalarT240.Terminal76FifthFourZeroAlgebra

/-! Shared late return from the same phase77 prefix32484 and its genuine cut1. -/
namespace W20ScalarT240.Terminal77FourFifthFourReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem four_fifth_step78 (c : Nat) (hc : c≤1) :
    step 78 [7,4,8,16,9] c=[8,11,12,15,6+c] := by
  have h := Terminal76FifthFourZero.zero_step78 1 c (by decide) hc
  have quotient : (8+1+c)/10=c := by omega
  simpa only [quotient] using h

theorem four_fifth_step79 (c e : Nat) (hc : c≤1) (he : e≤1) :
    step 79 [8,11,12,15,6+c] e=[17,3,6,11,13+2*c+e] := by
  have cc : c=0 ∨ c=1 := by omega
  have ec : e=0 ∨ e=1 := by omega
  rcases cc with rfl | rfl <;> rcases ec with rfl | rfl <;> rfl

theorem four_fifth_return_steps (c e : Nat) (hc : c≤1) (he : e≤1) :
    step 79 (step 78 (step 77 [3,2,4,8,4] 1) c) e=
      [17,3,6,11,13+2*c+e] := by
  rw [Terminal76FifthFourZero.zero_step77 1 (by decide),
    four_fifth_step78 c hc,four_fifth_step79 c e hc he]

theorem four_fifth_return_gate (c e : Nat) (hc : c≤1) (he : e≤1)
    (cover : 13+2*c+e=0 ∨ 13+2*c+e=1 ∨ 13+2*c+e=5 ∨
      13+2*c+e=9 ∨ 13+2*c+e=10 ∨ 13+2*c+e=14) :
    c=0 ∧ e=1 ∧ 13+2*c+e=14 := by omega

#print axioms four_fifth_step78
#print axioms four_fifth_step79
#print axioms four_fifth_return_steps
#print axioms four_fifth_return_gate
end W20ScalarT240.Terminal77FourFifthFourReturn
