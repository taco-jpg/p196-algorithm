import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Shared late arithmetic for Q77 prefix32485. Carries remain independent bits. -/
namespace W20ScalarT240.Terminal77FourFifthFiveReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem five_step76 (d a : Nat) (hd : d=1 ∨ d=10) (ha : a≤1) :
    step 76 [1,2,0,4,4,d] a=[3,2,4,8,5] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases hd with rfl | rfl <;> rcases ac with rfl | rfl <;> rfl

theorem five_step77 (b : Nat) (hb : b≤1) :
    step 77 [3,2,4,8,5] b=[7,4,8,16,10+b] := by
  have bc : b=0 ∨ b=1 := by omega
  rcases bc with rfl | rfl <;> rfl

theorem five_step78 (b c : Nat) (hb : b≤1) (hc : c≤1) :
    step 78 [7,4,8,16,10+b] c=[8,11,12,15,8+b] := by
  have bc : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;> rfl

theorem five_step79 (b e : Nat) (hb : b≤1) (he : e≤1) :
    step 79 [8,11,12,15,8+b] e=
      [17,3,6,11+(8+b+e)/10,(9+b)%10+(8+b+e)%10] := by
  have bc : b=0 ∨ b=1 := by omega
  have ec : e=0 ∨ e=1 := by omega
  rcases bc with rfl | rfl <;> rcases ec with rfl | rfl <;> rfl

theorem five_return_gate (b e : Nat) (hb : b≤1) (he : e≤1)
    (hcut : 0=(8+b+e)/10)
    (hcover : (9+b)%10+(8+b+e)%10=0 ∨
      (9+b)%10+(8+b+e)%10=1 ∨
      (9+b)%10+(8+b+e)%10=5 ∨
      (9+b)%10+(8+b+e)%10=9 ∨
      (9+b)%10+(8+b+e)%10=10 ∨
      (9+b)%10+(8+b+e)%10=14) :
    b=1 ∧ e=0 ∧ (9+b)%10+(8+b+e)%10=9 := by
  have bc : b=0 ∨ b=1 := by omega
  have ec : e=0 ∨ e=1 := by omega
  rcases bc with rfl | rfl <;> rcases ec with rfl | rfl <;> omega

#print axioms five_step76
#print axioms five_step77
#print axioms five_step78
#print axioms five_step79
#print axioms five_return_gate
end W20ScalarT240.Terminal77FourFifthFiveReturn
