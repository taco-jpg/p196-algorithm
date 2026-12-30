import P196.W20ScalarT240.Terminal11SevenFutureAlgebra

namespace W20ScalarT240.Terminal11SixFourth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def x12 (w a : Nat) : Nat := 2*w+a
def y13 (x b : Nat) : Nat := (x+1)%10+2+(x+b)/10
def z14 (y c : Nat) : Nat := 2*y+c
def u15 (z d : Nat) : Nat := (z+1)%10+6+(z+d)/10
def v16 (u e : Nat) : Nat := (u+1)%10+(u+e)%10
def r17 (v f : Nat) : Nat := (v+1)%10+1+(v+f)/10

def Selection (w a c : Nat) : Prop :=
  (w=0 ∧ a=0 ∧ c=1) ∨
  (w=1 ∧ a=0 ∧ c=1) ∨
  (w=2 ∧ c=0) ∨
  (w=3 ∧ a=0 ∧ c=0) ∨
  (w=4 ∧ a=1 ∧ c=1) ∨
  (w=5 ∧ a=1 ∧ c=1) ∨
  (w=6 ∧ a=1 ∧ c=0) ∨
  (w=7 ∧ c=0)

def LatePort (u e f r : Nat) : Prop :=
  (u=9 ∧ e=1 ∧ r=2) ∨
  (u=12 ∧ e=0 ∧ r=7) ∨
  (u=14 ∧ e=0 ∧ f=1 ∧ r=2) ∨
  (u=16 ∧ e=1 ∧ r=7)

theorem image11 (w a : Nat) (gate : (w+a)/10=0) :
    step 11 [1,7,6,w] a=[3,14,12,x12 w a] := by
  change [2+(1+(7+(6+(w+a)/10)/10)/10)%10,
    7+(7+(6+(w+a)/10)/10)%10,
    6+(6+(w+a)/10)%10,
    w%10+(w+a)%10]=[3,14,12,x12 w a]
  have last : w%10+(w+a)%10=x12 w a := by unfold x12; omega
  rw [gate,last]

theorem image12 (x b : Nat) (hx : x≤18) (hb : b≤1) :
    step 12 [3,14,12,x] b=[8,8,y13 x b] := by
  change [4+(3+(14+(12+(x+b)/10)/10)/10)%10,
    3+(14+(12+(x+b)/10)/10)%10,
    (x+1)%10+(12+(x+b)/10)%10]=[8,8,y13 x b]
  have quotient : (x+b)/10≤1 := by omega
  have first : 4+(3+(14+(12+(x+b)/10)/10)/10)%10=8 := by omega
  have second : 3+(14+(12+(x+b)/10)/10)%10=8 := by omega
  have last : (x+1)%10+(12+(x+b)/10)%10=y13 x b := by unfold y13; omega
  rw [first,second,last]

theorem image13 (y c : Nat) (gate : (y+c)/10=0) :
    step 13 [8,8,y] c=[17,16,z14 y c] := by
  change [9+(8+(8+(y+c)/10)/10)%10,
    8+(8+(y+c)/10)%10,
    y%10+(y+c)%10]=[17,16,z14 y c]
  have last : y%10+(y+c)%10=z14 y c := by unfold z14; omega
  rw [gate,last]

theorem image14 (z d : Nat) (hz : z≤18) (hd : d≤1) :
    step 14 [17,16,z] d=[8,15,u15 z d] := by
  change [8,7+(17+(16+(z+d)/10)/10)%10,
    (z+1)%10+(16+(z+d)/10)%10]=[8,15,u15 z d]
  have quotient : (z+d)/10≤1 := by omega
  have second : 7+(17+(16+(z+d)/10)/10)%10=15 := by omega
  have last : (z+1)%10+(16+(z+d)/10)%10=u15 z d := by unfold u15; omega
  rw [second,last]

theorem image15 (u e : Nat) (gate : (u+e)/10=1) :
    step 15 [8,15,u] e=[17,11,v16 u e] := by
  change [8+(8+(15+(u+e)/10)/10)%10,
    5+(15+(u+e)/10)%10,
    (u+1)%10+(u+e)%10]=[17,11,v16 u e]
  simp only [gate,v16]

theorem image16 (v f : Nat) (hv : v≤18) (hf : f≤1) :
    step 16 [17,11,v] f=[10,r17 v f] := by
  change [2+(17+(11+(v+f)/10)/10)%10,
    (v+1)%10+(11+(v+f)/10)%10]=[10,r17 v f]
  have quotient : (v+f)/10≤1 := by omega
  have first : 2+(17+(11+(v+f)/10)/10)%10=10 := by omega
  have last : (v+1)%10+(11+(v+f)/10)%10=r17 v f := by unfold r17; omega
  rw [first,last]

theorem late_inverse (u e f : Nat) (hu : u≤18) (he : e≤1) (hf : f≤1)
    (gate15 : (u+e)/10=1)
    (values17 : r17 (v16 u e) f=2 ∨ r17 (v16 u e) f=7) :
    LatePort u e f (r17 (v16 u e) f) := by
  have uCases : u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨
      u=14 ∨ u=15 ∨ u=16 ∨ u=17 ∨ u=18 := by omega
  have eCases : e=0 ∨ e=1 := by omega
  have fCases : f=0 ∨ f=1 := by omega
  rcases uCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases eCases with rfl | rfl
  all_goals rcases fCases with rfl | rfl
  all_goals simp_all [LatePort,r17,v16]

theorem middle_inverse (y c d : Nat) (lower : 2≤y) (hc : c≤1) (hd : d≤1)
    (gate13 : (y+c)/10=0)
    (values15 : u15 (z14 y c) d=9 ∨ u15 (z14 y c) d=12 ∨
      u15 (z14 y c) d=14 ∨ u15 (z14 y c) d=16) :
    (y=2 ∧ c=1) ∨ (y=3 ∧ c=1) ∨ (y=5 ∧ c=1) ∨
    (y=7 ∧ c=0) ∨ (y=8 ∧ c=0) ∨ (y=9 ∧ c=0) := by
  have yCases : y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=9 := by omega
  have cCases : c=0 ∨ c=1 := by omega
  have dCases : d=0 ∨ d=1 := by omega
  rcases yCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases cCases with rfl | rfl
  all_goals rcases dCases with rfl | rfl
  all_goals simp_all [u15,z14]

theorem source_inverse (w a b c : Nat) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (gate11 : (w+a)/10=0)
    (ports13 :
      (y13 (x12 w a) b=2 ∧ c=1) ∨
      (y13 (x12 w a) b=3 ∧ c=1) ∨
      (y13 (x12 w a) b=5 ∧ c=1) ∨
      (y13 (x12 w a) b=7 ∧ c=0) ∨
      (y13 (x12 w a) b=8 ∧ c=0) ∨
      (y13 (x12 w a) b=9 ∧ c=0)) :
    Selection w a c := by
  have wCases : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨
      w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 := by omega
  have aCases : a=0 ∨ a=1 := by omega
  have bCases : b=0 ∨ b=1 := by omega
  have cCases : c=0 ∨ c=1 := by omega
  rcases wCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases aCases with rfl | rfl
  all_goals rcases bCases with rfl | rfl
  all_goals rcases cCases with rfl | rfl
  all_goals simp_all [Selection,y13,x12]

theorem selected (w a b c d e f : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (gate11 : (w+a)/10=0)
    (gate13 : (y13 (x12 w a) b+c)/10=0)
    (gate15 : (u15 (z14 (y13 (x12 w a) b) c) d+e)/10=1)
    (values17 : r17 (v16 (u15 (z14 (y13 (x12 w a) b) c) d) e) f=2 ∨
      r17 (v16 (u15 (z14 (y13 (x12 w a) b) c) d) e) f=7) :
    Selection w a c ∧
    LatePort (u15 (z14 (y13 (x12 w a) b) c) d) e f
      (r17 (v16 (u15 (z14 (y13 (x12 w a) b) c) d) e) f) := by
  have yl : 2≤y13 (x12 w a) b := by unfold y13; omega
  have yb : y13 (x12 w a) b≤9 := by omega
  have zb : z14 (y13 (x12 w a) b) c≤18 := by unfold z14; omega
  have ub : u15 (z14 (y13 (x12 w a) b) c) d≤18 := by
    have quotient : (z14 (y13 (x12 w a) b) c+d)/10≤1 := by omega
    unfold u15
    omega
  have late := late_inverse _ e f ub he hf gate15 values17
  have values15 : u15 (z14 (y13 (x12 w a) b) c) d=9 ∨
      u15 (z14 (y13 (x12 w a) b) c) d=12 ∨
      u15 (z14 (y13 (x12 w a) b) c) d=14 ∨
      u15 (z14 (y13 (x12 w a) b) c) d=16 := by
    rcases late with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  exact ⟨source_inverse w a b c ha hb hc gate11
    (middle_inverse _ c d yl hc hd gate13 values15),late⟩

theorem selected_values (w a c : Nat) (h : Selection w a c) : w≤7 := by
  unfold Selection at h
  omega

#print axioms image11
#print axioms image12
#print axioms image13
#print axioms image14
#print axioms image15
#print axioms image16
#print axioms late_inverse
#print axioms middle_inverse
#print axioms source_inverse
#print axioms selected
#print axioms selected_values
end W20ScalarT240.Terminal11SixFourth
