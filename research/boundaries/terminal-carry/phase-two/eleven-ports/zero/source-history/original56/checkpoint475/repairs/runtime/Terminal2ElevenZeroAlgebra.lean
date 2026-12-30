import P196.W20ScalarT240.Terminal2ElevenNineAlgebra

namespace W20ScalarT240.Terminal2ElevenZero
open Terminal76Boundary Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def x3 (z a : Nat) : Nat := z%10+(z+a)/10

theorem zero_shape (b c w t : Nat) (port : SourcePort 0 b c w t) :
    c=1 ∧ w=5 ∧ t=8 := by
  rcases port with h | h | h | h | h <;> omega

theorem image2_zero (z a : Nat) (hz : z≤18) (ha : a≤1) :
    step 2 [3,9,11,0,z] a=[9,13,1,2,x3 z a] := by
  have quo : (z+a)/10≤1 := by omega
  have carry : ((z+a)/10)/10=0 := by omega
  have digit : ((z+a)/10)%10=(z+a)/10 := by omega
  change [9,
    9+(3+(9+(11+(0+(z+a)/10)/10)/10)/10)%10,
    1+(9+(11+(0+(z+a)/10)/10)/10)%10,
    1+(11+(0+(z+a)/10)/10)%10,
    z%10+(0+(z+a)/10)%10]=[9,13,1,2,x3 z a]
  simp only [Nat.zero_add,carry,digit,x3] <;> rfl

theorem x3_upper (z a : Nat) (hz : z≤18) (ha : a≤1) :
    x3 z a≤10 := by unfold x3; omega

theorem ten_forces (z a : Nat) (hz : z≤18) (ha : a≤1)
    (ten : x3 z a=10) : z=9 ∧ a=1 := by
  unfold x3 at ten
  have quotient : (z+a)/10≤1 := by omega
  have remainder : z%10<10 := Nat.mod_lt z (by decide)
  have digit : z%10=9 := by omega
  have carry : (z+a)/10=1 := by omega
  have decomposition := Nat.mod_add_div z 10
  have nine : z=9 := by omega
  have one : a=1 := by omega
  exact ⟨nine,one⟩

theorem image3_ten (a : Nat) (ha : a≤1) :
    step 3 [9,13,1,2,10] a=[0,7,3,5,a] := by
  have bits : a=0 ∨ a=1 := by omega
  rcases bits with rfl | rfl <;> rfl

theorem image4_zero (a : Nat) (ha : a≤1) :
    step 4 [0,7,3,5,0] a=[7,10,8,5] := by
  have bits : a=0 ∨ a=1 := by omega
  rcases bits with rfl | rfl <;> rfl

#print axioms zero_shape
#print axioms image2_zero
#print axioms x3_upper
#print axioms ten_forces
#print axioms image3_ten
#print axioms image4_zero
end W20ScalarT240.Terminal2ElevenZero
