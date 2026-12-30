import P196.W20ScalarT240.Terminal5FourteenSixteenNineClosedAlgebra

/-! The generic phase2 [3,9,13] incoming fibre. Its final phase5 fourth
coordinate is eight or nine; the W4=18, cut4=0 arm is retained explicitly. -/
namespace W20ScalarT240.Terminal2ThirteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def v3 (p b : Nat) : Nat := (p+1)%10+3+(p+b)/10
def w4 (v c : Nat) : Nat := v%10+(v+c)%10
def t5 (w d : Nat) : Nat := w%10+7+(w+d)/10
def x5 (w v d : Nat) : Nat := (v+w/10)%10+(w+d)%10

def Selection (p b c d : Nat) : Prop :=
  (p=0 ∧ c=1 ∧ d=0) ∨
  (p=9 ∧ b=1 ∧ c=1 ∧ d=0) ∨
  (p=5 ∧ c=0) ∨ (p=14 ∧ c=0)

theorem image2_three (b : Nat) (hb : b≤1) :
    step 2 [3,9,13] b=[9,13,3] := by
  have cut : (13+b)/10=1 := by omega
  change [9,9+(3+(9+(13+b)/10)/10)%10,
    3+(9+(13+b)/10)%10]=[9,13,3]
  simp only [cut]

theorem image3_three (c : Nat) (hc : c≤1) :
    step 3 [9,13,3] c=[0,7,7+c] := by
  change [0+(9+(13+(3+c)/10)/10)%10,
    4+(13+(3+c)/10)%10,4+(3+c)%10]=[0,7,7+c]
  have h0 : 0+(9+(13+(3+c)/10)/10)%10=0 := by omega
  have h1 : 4+(13+(3+c)/10)%10=7 := by omega
  have h2 : 4+(3+c)%10=7+c := by omega
  rw [h0,h1,h2]

theorem image4_three (c d : Nat) (hc : c≤1) (hd : d≤1) :
    step 4 [0,7,7+c] d=[7,14+c] := by
  change [7+(0+(7+(7+c+d)/10)/10)%10,
    (7+c)%10+(7+(7+c+d)/10)%10]=[7,14+c]
  have h0 : 7+(0+(7+(7+c+d)/10)/10)%10=7 := by omega
  have h1 : (7+c)%10+(7+(7+c+d)/10)%10=14+c := by omega
  rw [h0,h1]

theorem phase3_cut_zero (c : Nat) (hc : c≤1)
    (values : 14+c=9 ∨ 14+c=10 ∨ 14+c=14) : c=0 := by omega

theorem image2_four (p b : Nat) (hp : p≤18) (hb : b≤1) :
    step 2 [3,9,13,p] b=[9,13,3,v3 p b] := by
  have quotient : (p+b)/10≤1 := by omega
  change [9,9+(3+(9+(13+(p+b)/10)/10)/10)%10,
    3+(9+(13+(p+b)/10)/10)%10,
    (p+1)%10+(13+(p+b)/10)%10]=[9,13,3,v3 p b]
  have h1 : 9+(3+(9+(13+(p+b)/10)/10)/10)%10=13 := by omega
  have h2 : 3+(9+(13+(p+b)/10)/10)%10=3 := by omega
  have h3 : (p+1)%10+(13+(p+b)/10)%10=v3 p b := by
    unfold v3
    omega
  rw [h1,h2,h3]

theorem image3_four (v c : Nat) (cut : (v+c)/10=0) :
    step 3 [9,13,3,v] c=[0,7,7,w4 v c] := by
  change [0+(9+(13+(3+(v+c)/10)/10)/10)%10,
    4+(13+(3+(v+c)/10)/10)%10,
    4+(3+(v+c)/10)%10,v%10+(v+c)%10]=[0,7,7,w4 v c]
  simp only [cut,w4]

theorem image4_four (w d : Nat) (hw : w≤18) (hd : d≤1) :
    step 4 [0,7,7,w] d=[7,14,t5 w d] := by
  have quotient : (w+d)/10≤1 := by omega
  change [7+(0+(7+(7+(w+d)/10)/10)/10)%10,
    7+(7+(7+(w+d)/10)/10)%10,
    w%10+(7+(w+d)/10)%10]=[7,14,t5 w d]
  have h0 : 7+(0+(7+(7+(w+d)/10)/10)/10)%10=7 := by omega
  have h1 : 7+(7+(7+(w+d)/10)/10)%10=14 := by omega
  have h2 : w%10+(7+(w+d)/10)%10=t5 w d := by unfold t5; omega
  rw [h0,h1,h2]

theorem phase5_third_bound (w d : Nat) (hw : w≤18) (hd : d≤1) :
    t5 w d≤17 := by unfold t5; omega

theorem incoming_fourth_ports (p b c d : Nat)
    (hp : p≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (gate : (v3 p b+c)/10=0)
    (values : t5 (w4 (v3 p b) c) d=16 ∨ t5 (w4 (v3 p b) c) d=18) :
    t5 (w4 (v3 p b) c) d=16 ∧
    ((w4 (v3 p b) c=9 ∧ d=0) ∨ w4 (v3 p b) c=18) ∧
    Selection p b c d := by
  have vb : v3 p b≤9 := by omega
  have vcb : v3 p b+c≤9 := by omega
  have wlinear : w4 (v3 p b) c=2*v3 p b+c := by unfold w4; omega
  have wb : w4 (v3 p b) c≤18 := by omega
  have tb := phase5_third_bound _ d wb hd
  have sixteen : t5 (w4 (v3 p b) c) d=16 := by omega
  have wports : (w4 (v3 p b) c=9 ∧ d=0) ∨ w4 (v3 p b) c=18 := by
    have value := sixteen
    unfold t5 at value
    by_cases small : w4 (v3 p b) c≤8
    · have quotient : (w4 (v3 p b) c+d)/10=0 :=
        Nat.div_eq_of_lt (by omega)
      have residue : w4 (v3 p b) c%10=w4 (v3 p b) c :=
        Nat.mod_eq_of_lt (by omega)
      rw [quotient,residue] at value
      omega
    · by_cases nine : w4 (v3 p b) c=9
      · left
        exact ⟨nine,by rw [nine] at value; omega⟩
      · right
        have ten : 10≤w4 (v3 p b) c := by omega
        have quotient : (w4 (v3 p b) c+d)/10=1 := by omega
        have residue : w4 (v3 p b) c%10=w4 (v3 p b) c-10 := by omega
        rw [quotient,residue] at value
        omega
  have vports : (v3 p b=4 ∧ c=1 ∧ d=0) ∨ (v3 p b=9 ∧ c=0) := by
    rcases wports with p9 | p18 <;> omega
  have selected : Selection p b c d := by
    unfold Selection
    have image : v3 p b=(p+1)%10+3+(p+b)/10 := rfl
    by_cases small : p≤8
    · have linear : v3 p b=p+4 := by omega
      rcases vports with port | port <;> omega
    · by_cases nine : p=9
      · have linear : v3 p b=3+b := by
          rw [nine]
          have bit : b=0 ∨ b=1 := by omega
          rcases bit with rfl | rfl <;> rfl
        rcases vports with port | port <;> omega
      · have ten : 10≤p := by omega
        have linear : v3 p b=p-5 := by omega
        rcases vports with port | port <;> omega
  exact ⟨sixteen,wports,selected⟩

theorem image4_five (w v d k : Nat)
    (hw : w≤18) (hv : v≤18) (hd : d≤1) (hk : k≤1)
    (link : d=(v+k)/10) (port : (w=9 ∧ d=0) ∨ w=18) :
    step 4 [0,7,7,w,v] k=[7,14,16,x5 w v d] := by
  have quotient : (w+d)/10≤1 := by omega
  have h0 : 7+(0+(7+(7+(w+d)/10)/10)/10)%10=7 := by omega
  have h1 : 7+(7+(7+(w+d)/10)/10)%10=14 := by omega
  have h2 : w%10+(7+(w+d)/10)%10=16 := by
    rcases port with p9 | p18 <;> omega
  change [7+(0+(7+(7+(w+(v+k)/10)/10)/10)/10)%10,
    7+(7+(7+(w+(v+k)/10)/10)/10)%10,
    w%10+(7+(w+(v+k)/10)/10)%10,
    (v+w/10)%10+(w+(v+k)/10)%10]=[7,14,16,x5 w v d]
  simp only [←link,h0,h1,h2,x5]

theorem phase5_fourth_lower (w v d : Nat) (hd : d≤1)
    (port : (w=9 ∧ d=0) ∨ w=18) : 8≤x5 w v d := by
  unfold x5
  rcases port with p9 | p18 <;> omega

#print axioms image2_three
#print axioms image3_three
#print axioms image4_three
#print axioms phase3_cut_zero
#print axioms image2_four
#print axioms image3_four
#print axioms image4_four
#print axioms phase5_third_bound
#print axioms incoming_fourth_ports
#print axioms image4_five
#print axioms phase5_fourth_lower
end W20ScalarT240.Terminal2ThirteenClosed
