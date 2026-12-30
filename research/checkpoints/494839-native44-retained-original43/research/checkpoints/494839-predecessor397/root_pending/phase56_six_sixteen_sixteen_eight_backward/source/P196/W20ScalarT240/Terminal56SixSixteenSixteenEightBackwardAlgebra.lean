import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightIncomingAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem no_zero_one_scalar (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ¬ (scalarCarry (base+55)=0 ∧ scalarCarry (base+56)=1) := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

def Source54 (t m B a : Nat) : Prop :=
  (t,m,B,a)∈[(5,0,0,0),(5,0,0,1),(14,0,0,0),(14,0,0,1),(14,9,1,1)]

theorem source54_ports (t l m B a : Nat)
    (ht : t=5 ∨ t=14) (hl : l≤1) (hm : m≤18)
    (hB : B≤1) (ha : a≤1)
    (link : B=(m+a)/10)
    (image : 5=(m+(t+l)/10)%10+(t+B)%10) :
    Source54 t m B a := by
  unfold Source54
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases ht with rfl | rfl
  · have low : (5+l)/10=0 := by omega
    have high : (5+B)%10=5+B := by omega
    rw [low,high] at image
    omega
  · have low : (14+l)/10=1 := by omega
    have high : (14+B)%10=4+B := by omega
    rw [low,high] at image
    omega

#print axioms no_zero_one_scalar
#print axioms source54_ports
end W20ScalarT240.Terminal56SixSixteenSixteenEightBackward
