import P196.W20ScalarT240.Terminal0OneLargeFourthAlgebra

/-! A next-column obstruction removes the two phase5-second9 ports.
The six-port predecessor is reused unchanged; no finite table is recomputed. -/
namespace W20ScalarT240.Terminal0OneLargeFourthRefined
open Terminal76Boundary Terminal0OneLargeFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def RefinedSelected (n a c m : Nat) : Prop :=
  (n=13 ∧ a=1 ∧ c=0 ∧ m=10) ∨
  (n=14 ∧ a=1 ∧ c=0 ∧ m=14) ∨
  (n=15 ∧ a=1 ∧ c=1 ∧ m=10) ∨
  (n=16 ∧ a=1 ∧ c=1 ∧ m=14)

theorem image_two (u k : Nat) (hu : u≤18) (hk : k≤1) :
    step 4 [0,7,2,u] k=[7,9,u%10+2+(u+k)/10] := by
  have quotient : (u+k)/10≤1 := by omega
  change [7+(0+(7+(2+(u+k)/10)/10)/10)%10,
    2+(7+(2+(u+k)/10)/10)%10,
    u%10+(2+(u+k)/10)%10]=[7,9,u%10+2+(u+k)/10]
  have h0 : 7+(0+(7+(2+(u+k)/10)/10)/10)%10=7 := by omega
  have h1 : 2+(7+(2+(u+k)/10)/10)%10=9 := by omega
  have h2 : u%10+(2+(u+k)/10)%10=u%10+2+(u+k)/10 := by omega
  rw [h0,h1,h2]

theorem image_eleven (u k : Nat) (hu : u≤18) (hk : k≤1) :
    step 4 [0,7,11,u] k=[7,9,(u+1)%10+1+(u+k)/10] := by
  have quotient : (u+k)/10≤1 := by omega
  change [7+(0+(7+(11+(u+k)/10)/10)/10)%10,
    1+(7+(11+(u+k)/10)/10)%10,
    (u+1)%10+(11+(u+k)/10)%10]=[7,9,(u+1)%10+1+(u+k)/10]
  have h0 : 7+(0+(7+(11+(u+k)/10)/10)/10)%10=7 := by omega
  have h1 : 1+(7+(11+(u+k)/10)/10)%10=9 := by omega
  have h2 : (u+1)%10+(11+(u+k)/10)%10=(u+1)%10+1+(u+k)/10 := by omega
  rw [h0,h1,h2]

theorem third_upper_two (u k : Nat) (hu : u≤18) (hk : k≤1) :
    u%10+2+(u+k)/10≤12 := by
  have quotient : (u+k)/10≤1 := by omega
  omega

theorem third_upper_eleven (u k : Nat) (hu : u≤18) (hk : k≤1) :
    (u+1)%10+1+(u+k)/10≤11 := by
  have quotient : (u+k)/10≤1 := by omega
  omega

theorem refined_selected (n a c m : Nat)
    (prior : Selected n a c m)
    (notTwo : third4 n a c≠2)
    (notEleven : third4 n a c≠11) :
    RefinedSelected n a c m := by
  rcases prior with h | h | h | h | h | h
  · rcases h with ⟨rfl,rfl,rfl,_⟩
    exact False.elim (notTwo rfl)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases h with ⟨rfl,rfl,rfl,_⟩
    exact False.elim (notEleven rfl)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem refined_carry (n a c m : Nat) (h : RefinedSelected n a c m) :
    a=1 ∧ (m=10 ∨ m=14) := by
  rcases h with h | h | h | h <;> omega

#print axioms image_two
#print axioms image_eleven
#print axioms third_upper_two
#print axioms third_upper_eleven
#print axioms refined_selected
#print axioms refined_carry
end W20ScalarT240.Terminal0OneLargeFourthRefined
