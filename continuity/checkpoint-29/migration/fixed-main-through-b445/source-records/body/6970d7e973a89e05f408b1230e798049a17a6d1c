import P196.W20ScalarT240.Terminal2ElevenNineLowEightSeventhAlgebra

namespace W20ScalarT240.Terminal2ElevenNineLowEightSevenSixteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def source3 (r : Nat) : List Nat := [9,13,1,1,15,12,14,r]
def source4 (v : Nat) : List Nat := [0,7,3,3,11,6,9,v]
def eighth4 (r a : Nat) : Nat := (r+1)%10+(r+a)%10
def seventh5 (v b : Nat) : Nat := v%10+(9+(v+b)/10)%10

/-- This is a projection of the retained six-arm port, with its inlet a free. -/
theorem selected_source (z t p e f g a b c r v q : Nat)
    (old : Terminal2ElevenNineLowEightSeventh.SevenPort
      z t p e f g a b c r v q)
    (source : p=7 ∨ p=16) :
    z=5 ∧ (t=7 ∨ t=16) ∧ f=1 ∧ g=0 ∧
    b=0 ∧ c=0 ∧ r=14 ∧ v=9 ∧ q=15 ∧
    ((p=7 ∧ e=0) ∨ (p=16 ∧ e=1)) := by
  unfold Terminal2ElevenNineLowEightSeventh.SevenPort at old
  omega

theorem old_eighth_values (z t f x y k : Nat)
    (old : Terminal2ElevenNineLowEightSeventh.EightPort z t f x y k)
    (source : z=5) :
    x=12 ∧ y=6 ∧ k=11 := by
  unfold Terminal2ElevenNineLowEightSeventh.EightPort at old
  omega

/-- Phase3 is the ordinary edge, without cropping the eighth coordinate. -/
theorem image3_eighth (r a : Nat) :
    (step 3 (source3 r) a).getD 7 0=eighth4 r a := by
  rfl

/-- Phase4 moves the eighth source coordinate into the seventh target. -/
theorem image4_seventh (v b : Nat) :
    (step 4 (source4 v) b).getD 6 0=seventh5 v b := by
  rfl

theorem eighth_positive (r a : Nat) (gate : (r+a)/10=0) :
    1≤eighth4 r a := by
  have sumlt : r+a<10 := by omega
  have rb : r≤9 := by omega
  have rem : (r+a)%10=r+a := Nat.mod_eq_of_lt sumlt
  by_cases nine : r=9
  · have azero : a=0 := by omega
    subst r
    subst a
    decide
  · have nextlt : r+1<10 := by omega
    unfold eighth4
    rw [Nat.mod_eq_of_lt nextlt,rem]
    omega

theorem seventh_bounds (r a v b : Nat)
    (gate3 : (r+a)/10=0) (image : v=eighth4 r a)
    (gate4 : (v+b)/10=0) :
    1≤v ∧ v≤9 ∧ seventh5 v b=v+9 ∧
    10≤seventh5 v b ∧ seventh5 v b≤18 := by
  have lower : 1≤v := by
    rw [image]
    exact eighth_positive r a gate3
  have upper : v≤9 := by omega
  have value : seventh5 v b=v+9 := by
    unfold seventh5
    rw [gate4,Nat.mod_eq_of_lt (by omega : v<10)]
  refine ⟨lower,upper,value,?_,?_⟩ <;> rw [value] <;> omega

/-- The two equality arms keep both new actual cut8 inlets zero. -/
def EighthPort (r a b v : Nat) : Prop :=
  (r≤3 ∧ v=2*r+1+a) ∨
  ((r=4 ∨ r=9) ∧ a=0 ∧ b=0 ∧ v=9)

theorem eighth_port (r a v b : Nat)
    (gate3 : (r+a)/10=0) (image : v=eighth4 r a)
    (gate4 : (v+b)/10=0) :
    EighthPort r a b v := by
  have sumlt : r+a<10 := by omega
  have rb : r≤9 := by omega
  have vb : v≤9 := by omega
  have rem : (r+a)%10=r+a := Nat.mod_eq_of_lt sumlt
  by_cases nine : r=9
  · have azero : a=0 := by omega
    have value : v=9 := by
      simpa only [eighth4,nine,azero] using image
    have bzero : b=0 := by omega
    exact Or.inr ⟨Or.inr nine,azero,bzero,value⟩
  · have nextlt : r+1<10 := by omega
    have value : v=2*r+1+a := by
      rw [eighth4,Nat.mod_eq_of_lt nextlt,rem] at image
      omega
    have small : r≤4 := by omega
    by_cases four : r=4
    · have azero : a=0 := by omega
      have bzero : b=0 := by omega
      have vnine : v=9 := by omega
      exact Or.inr ⟨Or.inl four,azero,bzero,vnine⟩
    · exact Or.inl ⟨by omega,value⟩

#print axioms selected_source
#print axioms old_eighth_values
#print axioms image3_eighth
#print axioms image4_seventh
#print axioms eighth_positive
#print axioms seventh_bounds
#print axioms eighth_port
end W20ScalarT240.Terminal2ElevenNineLowEightSevenSixteen
