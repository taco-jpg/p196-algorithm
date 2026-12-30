import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! The actual phase5 ten/seven branch forces its third-cut inlet to one. -/
namespace W20ScalarT240.Terminal5TenSevenCut
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

theorem step5_7107 (a : Nat) (ha : a≤1) :
    step 5 [7,10,7] a=[15,0,15+a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem step6_15015 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 6 [15,0,15+a] b=[10,6,6+a] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem step7_1066 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 7 [10,6,6+a] b=[1,13,12+2*a+b] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem step8_11312 (a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1) :
    step 8 [1,13,12+2*a+b] c=[5,7+2*a+b] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;>
    rcases cc with rfl | rfl <;> rfl

theorem step9_five_head (v c : Nat) (hv : v≤18) (hc : c≤1) :
    (step 9 [5,v] c).take 1=[10+(v+c)/10] := by
  change [5+(5+(v+c)/10)%10]=[10+(v+c)/10]
  have q : (v+c)/10≤1 := by omega
  have rem : (5+(v+c)/10)%10=5+(v+c)/10 := by omega
  rw [rem]
  congr 1
  omega

theorem phase10_gate (a b e : Nat) (ha : a≤1) (hb : b≤1) (he : e≤1)
    (head : 10+(7+2*a+b+e)/10=11) : a=1 := by omega

#print axioms step5_7107
#print axioms step6_15015
#print axioms step7_1066
#print axioms step8_11312
#print axioms step9_five_head
#print axioms phase10_gate
end W20ScalarT240.Terminal5TenSevenCut
