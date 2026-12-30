import P196.W20ScalarT240.Terminal2ElevenNineAlgebra
import P196.W20ScalarT240.Terminal5TenSixFourthAlgebra

namespace W20ScalarT240.Terminal2ElevenNineFifth
open Terminal76Boundary Terminal2ElevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def x3 (z : Nat) : Nat := (z+1)%10+9
def y4 (x a : Nat) : Nat := x%10+(x+a)%10
def u5 (y a : Nat) : Nat := y%10+3+(y+a)/10

def Port (z a y u D : Nat) : Prop :=
  (z=1 ∧ y=2+a ∧ u=5+a ∧ D=0) ∨
  (z=5 ∧ a=1 ∧ y=11 ∧ u=5 ∧ D=1) ∨
  (z=6 ∧ a=0 ∧ y=12 ∧ u=6 ∧ D=1)

theorem image2_five (z a : Nat) (gate : (z+a)/10=0) :
    step 2 [3,9,11,9,z] a=[9,13,1,1,x3 z] := by
  change [9,
    9+(3+(9+(11+(9+(z+a)/10)/10)/10)/10)%10,
    1+(9+(11+(9+(z+a)/10)/10)/10)%10,
    0+(11+(9+(z+a)/10)/10)%10,
    (z+1)%10+(9+(z+a)/10)%10]=[9,13,1,1,x3 z]
  simp only [gate,x3] <;> rfl

theorem image3_five (x a : Nat) (gate : (x+a)/10=1) :
    step 3 [9,13,1,1,x] a=[0,7,3,3,y4 x a] := by
  change [0+(9+(13+(1+(1+(x+a)/10)/10)/10)/10)%10,
    4+(13+(1+(1+(x+a)/10)/10)/10)%10,
    2+(1+(1+(x+a)/10)/10)%10,
    1+(1+(x+a)/10)%10,
    x%10+(x+a)%10]=[0,7,3,3,y4 x a]
  simp only [gate,y4] <;> rfl

theorem image4_five (y a : Nat) (hy : y≤18) (ha : a≤1) :
    step 4 [0,7,3,3,y] a=[7,10,6,u5 y a] := by
  change [7+(0+(7+(3+(3+(y+a)/10)/10)/10)/10)%10,
    3+(7+(3+(3+(y+a)/10)/10)/10)%10,
    3+(3+(3+(y+a)/10)/10)%10,
    y%10+(3+(y+a)/10)%10]=[7,10,6,u5 y a]
  have quotient : (y+a)/10≤1 := by omega
  have first : 7+(0+(7+(3+(3+(y+a)/10)/10)/10)/10)%10=7 := by omega
  have second : 3+(7+(3+(3+(y+a)/10)/10)/10)%10=10 := by omega
  have third : 3+(3+(3+(y+a)/10)/10)%10=6 := by omega
  have last : y%10+(3+(y+a)/10)%10=u5 y a := by unfold u5; omega
  rw [first,second,third,last]

theorem fifth_port (z a2 a3 a4 : Nat)
    (ha2 : a2≤1) (ha3 : a3≤1) (ha4 : a4≤1)
    (gate2 : (z+a2)/10=0)
    (gate3 : (x3 z+a3)/10=1)
    (values : u5 (y4 (x3 z) a3) a4∈[0,1,5,6]) :
    Port z a3 (y4 (x3 z) a3) (u5 (y4 (x3 z) a3) a4)
      ((y4 (x3 z) a3+a4)/10) := by
  have bound : z≤9 := by omega
  have notNine : z≠9 := by
    intro hz9
    have xx : x3 z=9 := by simp only [x3,hz9]
    have ao : a3=1 := by rw [xx] at gate3; omega
    have yy : y4 (x3 z) a3=9 := by rw [xx,ao]; rfl
    have vv := values
    simp only [List.mem_cons,List.not_mem_nil,or_false] at vv
    rw [yy] at vv
    unfold u5 at vv
    omega
  have small : z≤8 := by omega
  have xx : x3 z=z+10 := by unfold x3; omega
  have yy : y4 (x3 z) a3=2*z+a3 := by
    rw [xx]
    unfold y4
    omega
  have ybound : 2*z+a3≤17 := by omega
  have baseQuotient : (2*z+a3)/10=0 ∨ (2*z+a3)/10=1 := by omega
  have inletQuotient : (2*z+a3+a4)/10=0 ∨ (2*z+a3+a4)/10=1 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  unfold Port
  rw [yy] at values ⊢
  unfold u5 at values ⊢
  rcases baseQuotient with q0 | q1 <;>
    rcases inletQuotient with r0 | r1 <;> omega

theorem fifth_values (z a y u D : Nat) (ha : a≤1) (h : Port z a y u D) :
    z∈[1,5,6] ∧ (D=0 ↔ z=1) ∧ u∈[5,6] := by
  unfold Port at h
  simp only [List.mem_cons,List.mem_singleton]
  omega

#print axioms image2_five
#print axioms image3_five
#print axioms image4_five
#print axioms fifth_port
#print axioms fifth_values
end W20ScalarT240.Terminal2ElevenNineFifth
