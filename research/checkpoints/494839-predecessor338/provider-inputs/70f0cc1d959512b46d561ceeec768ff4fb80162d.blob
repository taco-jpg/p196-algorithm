import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! The same early phase9 [5,13] word cannot meet the heads at12 and13. -/
namespace W20ScalarT240.Terminal9FiveThirteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

theorem step9_513 (a : Nat) (ha : a≤1) :
    step 9 [5,13] a=[11,6+a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem step10_116 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 10 [11,6+a] b=[1,8+a] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem step11_18_raw (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 11 [1,8+a] b=
      [3+(8+a+b)/10,(8+a)%10+(8+a+b)%10] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem step11_18_zero (a b : Nat) (ha : a≤1) (hb : b≤1)
    (cut : (8+a+b)/10=0) :
    step 11 [1,8+a] b=[3,16+2*a+b] := by
  rw [step11_18_raw a b ha hb,cut]
  have left : (8+a)%10=8+a := by omega
  have right : (8+a+b)%10=8+a+b := by omega
  rw [left,right]
  have sum : 8+a+(8+a+b)=16+2*a+b := by omega
  rw [sum]

theorem step12_3high (a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (cut : (8+a+b)/10=0) :
    step 12 [3,16+2*a+b] c=[10+2*a+b] := by
  have pair : a+b≤1 := by omega
  change [(16+2*a+b)%10+(3+(16+2*a+b+c)/10)%10]=[10+2*a+b]
  have q : (16+2*a+b+c)/10=1 := by omega
  have r : (16+2*a+b)%10=6+2*a+b := by omega
  rw [q,r]
  congr 1
  omega

theorem high_head_ne_eight (a b : Nat) : 10+2*a+b≠8 := by omega

#print axioms step9_513
#print axioms step10_116
#print axioms step11_18_raw
#print axioms step11_18_zero
#print axioms step12_3high
#print axioms high_head_ne_eight
end W20ScalarT240.Terminal9FiveThirteen
