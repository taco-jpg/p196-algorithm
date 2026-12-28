import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact four-column late chain for the explicit Q77 prefix3248. -/
namespace W20ScalarT240.Terminal77FourEightDirect
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false

theorem eight_step77 (a : Nat) (ha : a≤1) :
    step 77 [3,2,4,8] a=[7,4,8,16+a] := by
  have h : a=0 ∨ a=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem eight_step78 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 78 [7,4,8,16+a] b=[8,11,12,15+a] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem eight_step79 (a e : Nat) (ha : a≤1) (he : e≤1) :
    step 79 [8,11,12,15+a] e=[17,3,6,11+2*a+e] := by
  have ac : a=0 ∨ a=1 := by omega
  have ec : e=0 ∨ e=1 := by omega
  rcases ac with rfl | rfl <;> rcases ec with rfl | rfl <;> rfl

theorem eight_return_gate (a e : Nat) (ha : a≤1) (he : e≤1)
    (hc : 11+2*a+e=0 ∨ 11+2*a+e=1 ∨ 11+2*a+e=2 ∨
      11+2*a+e=10 ∨ 11+2*a+e=11) : a=0 ∧ e=0 := by
  omega

#print axioms eight_step77
#print axioms eight_step78
#print axioms eight_step79
#print axioms eight_return_gate
end W20ScalarT240.Terminal77FourEightDirect
