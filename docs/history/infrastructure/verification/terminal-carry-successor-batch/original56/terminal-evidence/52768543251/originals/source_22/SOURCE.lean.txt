import P196.W20ScalarT240.Terminal5TenThirdAlgebra

namespace W20ScalarT240.Terminal5TenSixFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def u6 (w a : Nat) : Nat := 2*w+a
def v7 (x b : Nat) : Nat := (x+1)%10+3+(x+b)/10
def w8 (v c : Nat) : Nat := 2*v+c
def y9 (y d : Nat) : Nat := y%10+8+(y+d)/10
def z10 (z e : Nat) : Nat := (z+1)%10+(z+e)%10
def l11 (z f : Nat) : Nat := z%10+5+(z+f)/10

def Selection (w a b c : Nat) : Prop :=
  (w=0 ∧ a=1) ∨
  (w=1 ∧ a=1 ∧ c=1) ∨
  (w=4 ∧ a=1 ∧ b=0 ∧ c=0) ∨
  (w=5 ∧ a=0) ∨
  (w=6 ∧ a=0 ∧ c=1)

theorem image5 (w a : Nat) (gate : (w+a)/10=0) :
    step 5 [7,10,6,w] a=[15,0,13,u6 w a] := by
  change [7+(7+(10+(6+(w+a)/10)/10)/10)%10,
    0+(10+(6+(w+a)/10)/10)%10,
    7+(6+(w+a)/10)%10,
    w%10+(w+a)%10]=[15,0,13,u6 w a]
  have last : w%10+(w+a)%10=u6 w a := by unfold u6; omega
  rw [gate,last]

theorem image6 (x b : Nat) (hx : x≤18) (hb : b≤1) :
    step 6 [15,0,13,x] b=[10,6,4,v7 x b] := by
  change [10,1+(15+(0+(13+(x+b)/10)/10)/10)%10,
    3+(0+(13+(x+b)/10)/10)%10,
    (x+1)%10+(13+(x+b)/10)%10]=[10,6,4,v7 x b]
  have quotient : (x+b)/10≤1 := by omega
  have second : 1+(15+(0+(13+(x+b)/10)/10)/10)%10=6 := by omega
  have third : 3+(0+(13+(x+b)/10)/10)%10=4 := by omega
  have last : (x+1)%10+(13+(x+b)/10)%10=v7 x b := by unfold v7; omega
  rw [second,third,last]

theorem image7 (v c : Nat) (gate : (v+c)/10=0) :
    step 7 [10,6,4,v] c=[1,13,8,w8 v c] := by
  change [1+(10+(6+(4+(v+c)/10)/10)/10)%10,
    7+(6+(4+(v+c)/10)/10)%10,
    4+(4+(v+c)/10)%10,
    v%10+(v+c)%10]=[1,13,8,w8 v c]
  have last : v%10+(v+c)%10=w8 v c := by unfold w8; omega
  rw [gate,last]

theorem image8 (y d : Nat) (hy : y≤18) (hd : d≤1) :
    step 8 [1,13,8,y] d=[5,12,y9 y d] := by
  change [3+(1+(13+(8+(y+d)/10)/10)/10)%10,
    9+(13+(8+(y+d)/10)/10)%10,
    y%10+(8+(y+d)/10)%10]=[5,12,y9 y d]
  have quotient : (y+d)/10≤1 := by omega
  have first : 3+(1+(13+(8+(y+d)/10)/10)/10)%10=5 := by omega
  have second : 9+(13+(8+(y+d)/10)/10)%10=12 := by omega
  have last : y%10+(8+(y+d)/10)%10=y9 y d := by unfold y9; omega
  rw [first,second,last]

theorem image9 (z e : Nat) (gate : (z+e)/10=1) :
    step 9 [5,12,z] e=[11,5,z10 z e] := by
  change [5+(5+(12+(z+e)/10)/10)%10,
    2+(12+(z+e)/10)%10,
    (z+1)%10+(z+e)%10]=[11,5,z10 z e]
  simp only [gate,z10]

theorem image10 (z f : Nat) (hz : z≤18) (hf : f≤1) :
    step 10 [11,5,z] f=[1,7,l11 z f] := by
  change [1,6+(11+(5+(z+f)/10)/10)%10,
    z%10+(5+(z+f)/10)%10]=[1,7,l11 z f]
  have quotient : (z+f)/10≤1 := by omega
  have second : 6+(11+(5+(z+f)/10)/10)%10=7 := by omega
  have last : z%10+(5+(z+f)/10)%10=l11 z f := by unfold l11; omega
  rw [second,last]

theorem late_inverse (z e f : Nat)
    (hz : z≤18) (he : e≤1) (hf : f≤1)
    (gate9 : (z+e)/10=1) (bound11 : l11 (z10 z e) f≤6) :
    (z=9 ∧ e=1) ∨ (z=10 ∧ e=0) ∨ (z=14 ∧ e=1) := by
  unfold l11 z10 at bound11
  omega

theorem middle_inverse (v c d : Nat)
    (lower : 3≤v) (hc : c≤1) (hd : d≤1)
    (gate7 : (v+c)/10=0)
    (values : y9 (w8 v c) d=9 ∨ y9 (w8 v c) d=10 ∨ y9 (w8 v c) d=14) :
    (v=3 ∧ c=0) ∨ (v=5 ∧ c=0) ∨
    (v=5 ∧ c=1) ∨ (v=7 ∧ c=1) := by
  have sum : v+c≤9 := by omega
  have upper : 2*v+c≤18 := by omega
  unfold y9 w8 at values
  by_cases small : 2*v+c≤8
  · have quotient : (2*v+c+d)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    have residue : (2*v+c)%10=2*v+c :=
      Nat.mod_eq_of_lt (by omega)
    rw [quotient,residue] at values
    omega
  · by_cases nine : 2*v+c=9
    · rw [nine] at values
      have bit : d=0 ∨ d=1 := by omega
      rcases bit with rfl | rfl <;> simp at values
    · have ten : 10≤2*v+c := by omega
      have quotient : (2*v+c+d)/10=1 := by omega
      have residue : (2*v+c)%10=2*v+c-10 := by omega
      rw [quotient,residue] at values
      omega

theorem source_inverse (w a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (gate5 : (w+a)/10=0)
    (port : (v7 (u6 w a) b=3 ∧ c=0) ∨
      (v7 (u6 w a) b=5 ∧ c=0) ∨
      (v7 (u6 w a) b=5 ∧ c=1) ∨
      (v7 (u6 w a) b=7 ∧ c=1)) :
    Selection w a b c := by
  have sum : w+a≤9 := by omega
  have upper : 2*w+a≤18 := by omega
  unfold v7 u6 at port
  unfold Selection
  by_cases small : 2*w+a≤8
  · have quotient : (2*w+a+b)/10=0 :=
      Nat.div_eq_of_lt (by omega)
    have residue : (2*w+a+1)%10=2*w+a+1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [quotient,residue] at port
    omega
  · by_cases nine : 2*w+a=9
    · have quotient : (9+b)/10=b := by
        have bit : b=0 ∨ b=1 := by omega
        rcases bit with rfl | rfl <;> rfl
      rw [nine,quotient] at port
      omega
    · have ten : 10≤2*w+a := by omega
      have quotient : (2*w+a+b)/10=1 := by omega
      have residue : (2*w+a+1)%10=2*w+a-9 := by omega
      rw [quotient,residue] at port
      omega

theorem selected (w a b c d e f : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (hd : d≤1) (he : e≤1) (hf : f≤1)
    (gate5 : (w+a)/10=0)
    (gate7 : (v7 (u6 w a) b+c)/10=0)
    (gate9 : (y9 (w8 (v7 (u6 w a) b) c) d+e)/10=1)
    (bound11 : l11 (z10 (y9 (w8 (v7 (u6 w a) b) c) d) e) f≤6) :
    Selection w a b c := by
  have vb : v7 (u6 w a) b≤9 := by omega
  have vl : 3≤v7 (u6 w a) b := by unfold v7; omega
  have yb : w8 (v7 (u6 w a) b) c≤18 := by unfold w8; omega
  have zb : y9 (w8 (v7 (u6 w a) b) c) d≤18 := by
    have quotient : (w8 (v7 (u6 w a) b) c+d)/10≤1 := by omega
    unfold y9
    omega
  have late := late_inverse _ e f zb he hf gate9 bound11
  have values : y9 (w8 (v7 (u6 w a) b) c) d=9 ∨
      y9 (w8 (v7 (u6 w a) b) c) d=10 ∨
      y9 (w8 (v7 (u6 w a) b) c) d=14 := by
    rcases late with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1)
  exact source_inverse w a b c ha hb hc gate5
    (middle_inverse _ c d vl hc hd gate7 values)

theorem selected_values (w a b c : Nat) (h : Selection w a b c) :
    w∈[0,1,4,5,6] := by
  unfold Selection at h
  simp only [List.mem_cons,List.mem_singleton]
  omega

theorem four_port (a b c : Nat) (h : Selection 4 a b c) :
    a=1 ∧ b=0 ∧ c=0 := by
  unfold Selection at h
  omega

#print axioms image5
#print axioms image6
#print axioms image7
#print axioms image8
#print axioms image9
#print axioms image10
#print axioms late_inverse
#print axioms middle_inverse
#print axioms source_inverse
#print axioms selected
#print axioms selected_values
#print axioms four_port
end W20ScalarT240.Terminal5TenSixFourth
