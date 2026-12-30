import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact return arithmetic after phase76 prefix120440. -/
namespace W20ScalarT240.Terminal76FifthFourZero
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

theorem zero_step76 (a : Nat) (ha : a≤1) :
    step 76 [1,2,0,4,4,0] a=[3,2,4,8,4] := by
  have ac : a=0 ∨ a=1 := by omega
  rcases ac with rfl | rfl <;> rfl

theorem zero_step77 (b : Nat) (hb : b≤1) :
    step 77 [3,2,4,8,4] b=[7,4,8,16,8+b] := by
  have bc : b=0 ∨ b=1 := by omega
  rcases bc with rfl | rfl <;> rfl

theorem zero_step78 (b c : Nat) (hb : b≤1) (hc : c≤1) :
    step 78 [7,4,8,16,8+b] c=
      [8,11,12,15,(9+b)%10+6+(8+b+c)/10] := by
  have bc : b=0 ∨ b=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;> rfl

theorem zero_return_steps (a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1) :
    step 78 (step 77 (step 76 [1,2,0,4,4,0] a) b) c=
      [8,11,12,15,(9+b)%10+6+(8+b+c)/10] := by
  rw [zero_step76 a ha,zero_step77 b hb,zero_step78 b c hb hc]

theorem zero_return_gate (b c e : Nat) (hb : b≤1) (hc : c≤1) (he : e≤1)
    (required : 0=((9+b)%10+6+(8+b+c)/10+e)/10) : b=1 := by
  have bc : b=0 ∨ b=1 := by omega
  rcases bc with b0 | b1
  · have quotient : (8+b+c)/10=0 := by omega
    have residue : (9+b)%10=9 := by omega
    omega
  · exact b1

theorem zero_seventh_step76 (v a : Nat) (hv : v≤18) (ha : a≤1) :
    step 76 [1,2,0,4,4,0,v] a=[3,2,4,8,4,v%10+(v+a)/10] := by
  have vc : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨
      v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 := by omega
  have ac : a=0 ∨ a=1 := by omega
  rcases vc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rfl

theorem zero_seventh_gate (v a b : Nat) (hv : v≤18) (ha : a≤1) (hb : b≤1)
    (required : 1=(v%10+(v+a)/10+b)/10) : v=9 ∨ v=18 := by
  have vc : v≤8 ∨ v=9 ∨ (10≤v ∧ v≤17) ∨ v=18 := by omega
  rcases vc with low | nine | middle | eighteen
  · have quotient : (v+a)/10=0 := by omega
    have residue : v%10=v := by omega
    omega
  · exact Or.inl nine
  · have quotient : (v+a)/10=1 := by omega
    have residue : v%10+10=v := by omega
    omega
  · exact Or.inr eighteen

#print axioms zero_step76
#print axioms zero_step77
#print axioms zero_step78
#print axioms zero_return_steps
#print axioms zero_return_gate
#print axioms zero_seventh_step76
#print axioms zero_seventh_gate
end W20ScalarT240.Terminal76FifthFourZero
