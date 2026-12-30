import P196.W20ScalarT240.Terminal2ElevenPortsAlgebra
import P196.W20ScalarT240.Terminal5TenSixFourthAlgebra

namespace W20ScalarT240.Terminal2ElevenFourThirteen
open Terminal76Boundary Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def x3 (p z a : Nat) : Nat := (z+(p+1)/10)%10+(p+(z+a)/10)%10
def y4 (x a : Nat) : Nat := 2*x+a
def u5 (y a : Nat) : Nat := (y+1)%10+2+(y+a)/10

theorem source_shape (p b c w t : Nat) (hp : p=4 ∨ p=13)
    (port : SourcePort p b c w t) : c=0 ∧ w=12 ∧ t=6 := by
  rcases port with h | h | h | h | h <;> omega

theorem third_fourth_six (p b : Nat) (hp : p=4 ∨ p=13) (hb : b≤1) :
    v3 p b=6 := by
  unfold v3
  rcases hp with h | h <;> omega

theorem image2_five (p z a : Nat) (hp : p=4 ∨ p=13)
    (hz : z≤18) (ha : a≤1) :
    step 2 [3,9,11,p,z] a=[9,13,1,6,x3 p z a] := by
  have quotient : (z+a)/10≤1 := by omega
  change [9,9+(3+(9+(11+(p+(z+a)/10)/10)/10)/10)%10,
    1+(9+(11+(p+(z+a)/10)/10)/10)%10,
    (p+1)%10+(11+(p+(z+a)/10)/10)%10,
    (z+(p+1)/10)%10+(p+(z+a)/10)%10]=[9,13,1,6,x3 p z a]
  have second : 9+(3+(9+(11+(p+(z+a)/10)/10)/10)/10)%10=13 := by
    rcases hp with h | h <;> omega
  have third : 1+(9+(11+(p+(z+a)/10)/10)/10)%10=1 := by
    rcases hp with h | h <;> omega
  have fourth : (p+1)%10+(11+(p+(z+a)/10)/10)%10=6 := by
    rcases hp with h | h <;> omega
  rw [second,third,fourth]
  rfl

theorem image3_five (x a : Nat) (gate : (x+a)/10=0) :
    step 3 [9,13,1,6,x] a=[0,7,3,12,y4 x a] := by
  change [0+(9+(13+(1+(6+(x+a)/10)/10)/10)/10)%10,
    4+(13+(1+(6+(x+a)/10)/10)/10)%10,
    2+(1+(6+(x+a)/10)/10)%10,
    6+(6+(x+a)/10)%10,
    x%10+(x+a)%10]=[0,7,3,12,y4 x a]
  have last : x%10+(x+a)%10=y4 x a := by unfold y4; omega
  rw [gate,last]

theorem image4_five (y a : Nat) (hy : y≤18) (ha : a≤1) :
    step 4 [0,7,3,12,y] a=[7,10,6,u5 y a] := by
  change [7+(0+(7+(3+(12+(y+a)/10)/10)/10)/10)%10,
    3+(7+(3+(12+(y+a)/10)/10)/10)%10,
    2+(3+(12+(y+a)/10)/10)%10,
    (y+1)%10+(12+(y+a)/10)%10]=[7,10,6,u5 y a]
  have quotient : (y+a)/10≤1 := by omega
  have first : 7+(0+(7+(3+(12+(y+a)/10)/10)/10)/10)%10=7 := by omega
  have second : 3+(7+(3+(12+(y+a)/10)/10)/10)%10=10 := by omega
  have third : 2+(3+(12+(y+a)/10)/10)%10=6 := by omega
  have last : (y+1)%10+(12+(y+a)/10)%10=u5 y a := by unfold u5; omega
  rw [first,second,third,last]

theorem fifth_gate (p z a2 a3 a4 : Nat) (hp : p=4 ∨ p=13)
    (hz : z≤18) (ha2 : a2≤1) (ha3 : a3≤1) (ha4 : a4≤1)
    (gate3 : (x3 p z a2+a3)/10=0)
    (values : u5 (y4 (x3 p z a2) a3) a4∈[0,1,5,6]) :
    z∈[1,2,10,11] ∧
    (y4 (x3 p z a2) a3+a4)/10=1 ∧
    ((x3 p z a2=5 ∧ a3=1 ∧ y4 (x3 p z a2) a3=11 ∧
        u5 (y4 (x3 p z a2) a3) a4=5) ∨
     (x3 p z a2=6 ∧ a3=0 ∧ y4 (x3 p z a2) a3=12 ∧
        u5 (y4 (x3 p z a2) a3) a4=6)) := by
  have xb : x3 p z a2≤9 := by omega
  have xl : 3≤x3 p z a2 := by
    unfold x3
    rcases hp with h | h <;> omega
  have yl : 6≤y4 (x3 p z a2) a3 := by unfold y4; omega
  have yb : y4 (x3 p z a2) a3≤18 := by unfold y4; omega
  have yv : y4 (x3 p z a2) a3=11 ∨ y4 (x3 p z a2) a3=12 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at values
    unfold u5 at values
    omega
  have ports :
      (x3 p z a2=5 ∧ a3=1 ∧ y4 (x3 p z a2) a3=11 ∧
        u5 (y4 (x3 p z a2) a3) a4=5) ∨
      (x3 p z a2=6 ∧ a3=0 ∧ y4 (x3 p z a2) a3=12 ∧
        u5 (y4 (x3 p z a2) a3) a4=6) := by
    unfold y4 u5 at yv ⊢
    omega
  have zs : z∈[1,2,10,11] := by
    simp only [List.mem_cons,List.mem_singleton]
    have xv : x3 p z a2=5 ∨ x3 p z a2=6 := by
      rcases ports with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    unfold x3 at xv
    rcases hp with h | h <;> omega
  have cut : (y4 (x3 p z a2) a3+a4)/10=1 := by omega
  exact ⟨zs,cut,ports⟩

#print axioms source_shape
#print axioms third_fourth_six
#print axioms image2_five
#print axioms image3_five
#print axioms image4_five
#print axioms fifth_gate
end W20ScalarT240.Terminal2ElevenFourThirteen
