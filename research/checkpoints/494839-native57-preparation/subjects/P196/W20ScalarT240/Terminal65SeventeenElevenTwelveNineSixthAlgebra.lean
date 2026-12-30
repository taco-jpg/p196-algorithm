import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineAlgebra

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNineSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seven62 (p a : Nat) : Nat := p%10+(p+a)%10

def seven63 (u b : Nat) : Nat := (u+1)%10+(17+(u+b)/10)%10

def seven64 (v c : Nat) : Nat := (v+1)%10+(v+c)%10

def six65 (w d : Nat) : Nat := (w+1)%10+(10+(w+d)/10)%10

def six66 (y e : Nat) : Nat := (y+1)%10+(y+e)%10

def six67 (n f : Nat) : Nat := n%10+(9+(n+f)/10)%10

def six68 (l g : Nat) : Nat := (l+1)%10+(l+g)%10

def five69 (z h : Nat) : Nat := (z+1)%10+(11+(z+h)/10)%10

theorem image61 (p a : Nat) :
    (step 61 [7,8,12,14,13,8,p] a).getD 6 0=seven62 p a := by rfl

theorem image62 (u b : Nat) :
    (step 62 [15,17,5,10,7,17,u] b).getD 6 0=seven63 u b := by rfl

theorem image63 (v c : Nat) :
    (step 63 [7,14,13,6,8,15,v] c).getD 6 0=seven64 v c := by rfl

theorem image64 (w d : Nat) :
    ((step 64 [15,9,7,13,17,10,w] d).take 6).getD 5 0=six65 w d := by rfl

theorem image65 (y e : Nat) :
    (step 65 [5,17,11,12,9,y] e).getD 5 0=six66 y e := by rfl

theorem image66 (n f : Nat) :
    (step 66 [11,15,4,5,9,n] f).getD 5 0=six67 n f := by rfl

theorem image67 (l g : Nat) :
    (step 67 [11,8,10,9,15,l] g).getD 5 0=six68 l g := by rfl

theorem image68 (z h : Nat) :
    ((step 68 [3,18,1,0,11,z] h).take 5).getD 4 0=five69 z h := by rfl

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

theorem incoming65_values (u v w y b c d e : Nat)
    (hu : u≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (v_eq : v=seven63 u b) (w_eq : w=seven64 v c) (y_eq : y=six65 w d)
    (middle : (v+c)/10=0) (target : (y+e)/10=0) :
    y∈[0,1,7,8,9] := by
  have lower : 7≤v := by
    have quotient : (u+b)/10≤1 := by omega
    have right : (17+(u+b)/10)%10=7+(u+b)/10 := by
      rcases bit_cases ((u+b)/10) quotient with hq | hq <;> simp only [hq] <;> rfl
    unfold seven63 at v_eq
    rw [right] at v_eq
    omega
  have values : v=7 ∨ v=8 ∨ v=9 := by omega
  clear hu hb v_eq u b
  rcases values with rfl | rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals rcases bit_cases d hd with rfl | rfl
  all_goals simp only [seven64,six65] at w_eq y_eq
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false]
  all_goals omega

theorem incoming69_ports (y e n f l g z h q : Nat)
    (hy : y∈[0,1,7,8,9])
    (he : e≤1) (hf : f≤1) (hg : g≤1) (hh : h≤1)
    (n_eq : n=six66 y e) (l_eq : l=six67 n f)
    (z_eq : z=six68 l g) (q_eq : q=five69 z h)
    (source : (y+e)/10=0) (first : (n+f)/10=1)
    (middle : (l+g)/10=0) :
    q≠3 ∧ (q=8 → y=8 ∧ e=0 ∧ n=17 ∧ l=7 ∧ g=0 ∧ z=15 ∧ (z+h)/10=1) := by
  have l_image : l=n%10 := by
    unfold six67 at l_eq
    rw [first] at l_eq
    exact l_eq
  have zbound : z≤18 := by
    have left := Nat.mod_lt (l+1) (by decide : 0<10)
    have right := Nat.mod_lt (l+g) (by decide : 0<10)
    unfold six68 at z_eq
    omega
  have quotient : (z+h)/10≤1 := by omega
  have right : (11+(z+h)/10)%10=1+(z+h)/10 := by
    rcases bit_cases ((z+h)/10) quotient with hq | hq <;> simp only [hq] <;> rfl
  have q_image : q=(z+1)%10+1+(z+h)/10 := by
    unfold five69 at q_eq
    rw [right] at q_eq
    omega
  clear l_eq q_eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals rcases bit_cases e he with rfl | rfl
  all_goals rcases bit_cases g hg with rfl | rfl
  all_goals unfold six66 at n_eq
  all_goals unfold six68 at z_eq
  all_goals constructor
  all_goals intro hq
  all_goals omega

#print axioms image61
#print axioms image62
#print axioms image63
#print axioms image64
#print axioms image65
#print axioms image66
#print axioms image67
#print axioms image68
#print axioms incoming65_values
#print axioms incoming69_ports
end W20ScalarT240.Terminal65SeventeenElevenTwelveNineSixth
