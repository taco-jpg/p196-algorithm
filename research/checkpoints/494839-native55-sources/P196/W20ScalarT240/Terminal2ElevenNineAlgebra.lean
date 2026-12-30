import P196.W20ScalarT240.Terminal2ElevenPortsAlgebra

namespace W20ScalarT240.Terminal2ElevenNine
open Terminal76Boundary Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def RefinedPort (p b c w t : Nat) : Prop :=
  (t=6 ∧ w=3 ∧ p=9 ∧ b=0 ∧ c=1) ∨
  (t=6 ∧ w=12 ∧ (p=4 ∨ p=13) ∧ c=0) ∨
  (t=8 ∧ w=5 ∧ p=0 ∧ c=1) ∨
  (t=8 ∧ w=14 ∧ (p=5 ∨ p=14) ∧ c=0)

theorem nine_one_shape (b c w t : Nat)
    (port : SourcePort 9 b c w t) (one : b=1) :
    c=1 ∧ w=5 ∧ t=8 := by
  rcases port with h | h | h | h | h <;> omega

theorem image2_nine (z a : Nat) (gate : (z+a)/10=1) :
    step 2 [3,9,11,9,z] a=[9,13,1,2,(z+1)%10] := by
  change [9,
    9+(3+(9+(11+(9+(z+a)/10)/10)/10)/10)%10,
    1+(9+(11+(9+(z+a)/10)/10)/10)%10,
    0+(11+(9+(z+a)/10)/10)%10,
    (z+1)%10+(9+(z+a)/10)%10]=[9,13,1,2,(z+1)%10]
  simp only [gate] <;> rfl

theorem small_carry_one (x a : Nat) (hx : x≤9) (ha : a≤1)
    (gate : (x+a)/10=1) : x=9 ∧ a=1 := by omega

theorem image3_nine :
    step 3 [9,13,1,2,9] 1=[0,7,3,5,9] := by rfl

theorem image4_nine (a : Nat) (ha : a≤1) :
    step 4 [0,7,3,5,9] a=[7,10,8,14+a] := by
  have bits : a=0 ∨ a=1 := by omega
  rcases bits with rfl | rfl <;> rfl

theorem refined_port (p b c w t : Nat)
    (prior : SourcePort p b c w t)
    (cut_zero : p=9 → b=0) : RefinedPort p b c w t := by
  rcases prior with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · have zero := cut_zero h.2.2.1
    omega
  · exact Or.inr (Or.inr (Or.inr h))

theorem nine_six (b c w t : Nat) (port : RefinedPort 9 b c w t) :
    b=0 ∧ c=1 ∧ w=3 ∧ t=6 := by
  rcases port with h | h | h | h <;> omega

#print axioms nine_one_shape
#print axioms image2_nine
#print axioms small_carry_one
#print axioms image3_nine
#print axioms image4_nine
#print axioms refined_port
#print axioms nine_six
end W20ScalarT240.Terminal2ElevenNine
