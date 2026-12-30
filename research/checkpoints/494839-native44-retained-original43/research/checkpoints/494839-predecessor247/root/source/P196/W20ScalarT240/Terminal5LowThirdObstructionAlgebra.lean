import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact unchanged valid helper extraction from rejected source 9d495c.
The false first step of that source is excluded from this module. -/
namespace W20ScalarT240.Terminal5LowThirdObstruction
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem step7_1065 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 7 [10,6,5+a] b=[1,13,10+2*a+b] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem step8_11310 (a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1) :
    step 8 [1,13,10+2*a+b] c=[5,5+2*a+b] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;>
    rcases cc with rfl | rfl <;> rfl

theorem step9_five_low_head (v c : Nat) (hv : v≤8) (hc : c≤1) :
    (step 9 [5,v] c).take 1=[10] := by
  change [5+(5+(v+c)/10)%10]=[10]
  have q : (v+c)/10=0 := by omega
  rw [q]

#print axioms step7_1065
#print axioms step8_11310
#print axioms step9_five_low_head
end W20ScalarT240.Terminal5LowThirdObstruction
