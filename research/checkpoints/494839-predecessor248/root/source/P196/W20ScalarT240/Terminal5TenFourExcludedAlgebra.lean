import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact branch equations for actual phase5 prefix [7,10,4]. -/
namespace W20ScalarT240.Terminal5TenFourExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem step5_7104 (a : Nat) (ha : a≤1) :
    step 5 [7,10,4] a=[15,0,9+a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem step6_1509 (a : Nat) (ha : a≤1) :
    step 6 [15,0,9] a=[10,6,9+a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem step6_15010 (a : Nat) (ha : a≤1) :
    step 6 [15,0,10] a=[10,6,1] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem step7_1061 (a : Nat) (ha : a≤1) :
    step 7 [10,6,1] a=[1,13,2+a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem step8_1132 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 8 [1,13,2+a] b=[5,6+a] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem step7_1069_zero : step 7 [10,6,9] 0=[1,13,18] := by rfl
theorem step7_1069_one : step 7 [10,6,9] 1=[1,14,9] := by rfl

theorem step7_10610 (a : Nat) (ha : a≤1) :
    step 7 [10,6,10] a=[1,14,a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem step8_114_head (p c : Nat) (hp : p≤18) (hc : c≤1) :
    (step 8 [1,14,p] c).take 1=[6] := by
  change [4+(1+(14+(p+c)/10)/10)%10]=[6]
  have q : (p+c)/10≤1 := by omega
  have q2 : (14+(p+c)/10)/10=1 := by omega
  rw [q2]

theorem step8_11318 (a : Nat) (ha : a≤1) :
    step 8 [1,13,18] a=[5,13] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

#print axioms step5_7104
#print axioms step6_1509
#print axioms step6_15010
#print axioms step7_1061
#print axioms step8_1132
#print axioms step7_1069_zero
#print axioms step7_1069_one
#print axioms step7_10610
#print axioms step8_114_head
#print axioms step8_11318
end W20ScalarT240.Terminal5TenFourExcluded
