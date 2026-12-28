import P196.W20ScalarT240.Terminal0SixTenFifthAlgebra

/-! Reuse the early173610 equations for the return-five phase3 cut. -/
namespace W20ScalarT240.Terminal0SixTenFive
open Terminal76Boundary Terminal0SixTenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem five_step0 (a : Nat) (ha : a≤1) :
    step 0 [17,3,6,10,5] a=[11,9,7,6] := by
  rw [step0_173610 5 a (by decide) ha]
  have q : (5+a)/10=0 := by omega
  rw [q]

theorem five_step1_one : step 1 [11,9,7,6] 1=[3,9,15,13] := by
  exact step1_1197 6 1 (by decide) (by decide)

theorem five_step2 (a : Nat) (ha : a≤1) :
    step 2 [3,9,15,13] a=[9,13,5,10] := by
  rw [step2_3915 0 13 a (by decide) (by decide) ha]
  have q : (13+a)/10=1 := by omega
  rw [q]

theorem five_step3_one : step 3 [9,13,5,10] 1=[0,7,12,1] := by
  exact step3_9135 0 10 1 (by decide) (by decide) (by decide)

theorem five_step4_one (a : Nat) (ha : a≤1) :
    step 4 [0,7,12,1] a=[7,10,4] := by
  rw [step4_0711 0 1 1 a (by decide) (by decide) (by decide) ha]
  have q : (1+a)/10=0 := by omega
  rw [q]

theorem five_seventeen_step0 (a : Nat) (ha : a≤1) :
    step 0 [17,3,6,10,5,17] a=[11,9,7,6,13] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem five_seventeen_step1 (a : Nat) (ha : a≤1) :
    step 1 [11,9,7,6,13] a=[3,9,15,13,6+a] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem five_seventeen_step2 (a b : Nat) (ha : a≤1) (hb : b≤1) :
    step 2 [3,9,15,13,6+a] b=[9,13,5,10,10+a] := by
  have ac : a=0 ∨ a=1 := by omega
  have bc : b=0 ∨ b=1 := by omega
  rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rfl

theorem tail_ten_cut_one (a b : Nat) (ha : a≤1) (hb : b≤1) :
    (10+a+b)/10=1 := by omega

#print axioms five_step0
#print axioms five_step1_one
#print axioms five_step2
#print axioms five_step3_one
#print axioms five_step4_one
#print axioms five_seventeen_step0
#print axioms five_seventeen_step1
#print axioms five_seventeen_step2
#print axioms tail_ten_cut_one
end W20ScalarT240.Terminal0SixTenFive
