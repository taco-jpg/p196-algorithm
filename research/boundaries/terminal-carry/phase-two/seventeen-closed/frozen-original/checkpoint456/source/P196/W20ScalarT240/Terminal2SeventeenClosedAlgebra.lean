import P196.W20ScalarT240.Terminal5FourteenThirdAlgebra

/-! A shared incoming obstruction begins at actual phase2 [3,9,17].
Its pair-level carry is selected by the accepted phase5 second cover;
a distinct next column then has phase5 third at most15. -/
namespace W20ScalarT240.Terminal2SeventeenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def v3 (p b : Nat) : Nat := (p+1)%10+7+(p+b)/10
def w4 (v c : Nat) : Nat := v%10+(v+c)%10
def t5 (w d : Nat) : Nat := (w+1)%10+6+(w+d)/10

theorem image2_three (b : Nat) (hb : b≤1) :
    step 2 [3,9,17] b=[9,13,7] := by
  have quotient : (17+b)/10=1 := by omega
  change [9,9+(3+(9+(17+b)/10)/10)%10,
    7+(9+(17+b)/10)%10]=[9,13,7]
  simp only [quotient]

theorem image3_three (c : Nat) (hc : c≤1) :
    step 3 [9,13,7] c=[0,7,15+c] := by
  change [0+(9+(13+(7+c)/10)/10)%10,
    4+(13+(7+c)/10)%10,8+(7+c)%10]=[0,7,15+c]
  have h0 : 0+(9+(13+(7+c)/10)/10)%10=0 := by omega
  have h1 : 4+(13+(7+c)/10)%10=7 := by omega
  have h2 : 8+(7+c)%10=15+c := by omega
  rw [h0,h1,h2]

theorem image4_three (c d : Nat) (hc : c≤1) (hd : d≤1) :
    step 4 [0,7,15+c] d=[7,13+c] := by
  change [7+(0+(7+(15+c+d)/10)/10)%10,
    (15+c)%10+(7+(15+c+d)/10)%10]=[7,13+c]
  have h0 : 7+(0+(7+(15+c+d)/10)/10)%10=7 := by omega
  have h1 : (15+c)%10+(7+(15+c+d)/10)%10=13+c := by omega
  rw [h0,h1]

theorem phase3_cut_one (c : Nat) (hc : c≤1)
    (values : 13+c=9 ∨ 13+c=10 ∨ 13+c=14) : c=1 := by omega

theorem image2_four (p b : Nat) (hp : p≤18) (hb : b≤1) :
    step 2 [3,9,17,p] b=[9,13,7,v3 p b] := by
  have quotient : (p+b)/10≤1 := by omega
  change [9,9+(3+(9+(17+(p+b)/10)/10)/10)%10,
    7+(9+(17+(p+b)/10)/10)%10,
    (p+1)%10+(17+(p+b)/10)%10]=[9,13,7,v3 p b]
  have h1 : 9+(3+(9+(17+(p+b)/10)/10)/10)%10=13 := by omega
  have h2 : 7+(9+(17+(p+b)/10)/10)%10=7 := by omega
  have h3 : (p+1)%10+(17+(p+b)/10)%10=v3 p b := by
    unfold v3
    omega
  rw [h1,h2,h3]

theorem phase3_fourth_upper (p b : Nat) (hp : p≤18) (hb : b≤1) :
    v3 p b≤17 := by
  have quotient : (p+b)/10≤1 := by omega
  unfold v3
  omega

theorem image3_four (v c : Nat) (cut : (v+c)/10=1) :
    step 3 [9,13,7,v] c=[0,7,16,w4 v c] := by
  change [0+(9+(13+(7+(v+c)/10)/10)/10)%10,
    4+(13+(7+(v+c)/10)/10)%10,
    8+(7+(v+c)/10)%10,v%10+(v+c)%10]=[0,7,16,w4 v c]
  simp only [cut,w4]

theorem image4_four (w d : Nat) (hw : w≤18) (hd : d≤1) :
    step 4 [0,7,16,w] d=[7,14,t5 w d] := by
  have quotient : (w+d)/10≤1 := by omega
  change [7+(0+(7+(16+(w+d)/10)/10)/10)%10,
    6+(7+(16+(w+d)/10)/10)%10,
    (w+1)%10+(16+(w+d)/10)%10]=[7,14,t5 w d]
  have h0 : 7+(0+(7+(16+(w+d)/10)/10)/10)%10=7 := by omega
  have h1 : 6+(7+(16+(w+d)/10)/10)%10=14 := by omega
  have h2 : (w+1)%10+(16+(w+d)/10)%10=t5 w d := by
    unfold t5
    omega
  rw [h0,h1,h2]

theorem phase5_third_upper (v c d : Nat)
    (hv : v≤17) (hc : c≤1) (hd : d≤1) (cut : (v+c)/10=1) :
    t5 (w4 v c) d≤15 := by
  have lower : 9≤v := by omega
  by_cases nine : v=9
  · have cone : c=1 := by omega
    have wvalue : w4 v c=9 := by simp only [w4,nine,cone]
    rw [wvalue]
    unfold t5
    omega
  · have ten : 10≤v := by omega
    have wlinear : w4 v c=2*v+c-20 := by unfold w4; omega
    have wb : w4 v c≤15 := by omega
    by_cases low : w4 v c≤8
    · have quotient : (w4 v c+d)/10=0 := by omega
      have remainder : (w4 v c+1)%10=w4 v c+1 := by omega
      unfold t5
      rw [quotient,remainder]
      omega
    · by_cases wnine : w4 v c=9
      · rw [wnine]
        unfold t5
        omega
      · have quotient : (w4 v c+d)/10=1 := by omega
        have remainder : (w4 v c+1)%10=w4 v c-9 := by omega
        unfold t5
        rw [quotient,remainder]
        omega

#print axioms image2_three
#print axioms image3_three
#print axioms image4_three
#print axioms phase3_cut_one
#print axioms image2_four
#print axioms phase3_fourth_upper
#print axioms image3_four
#print axioms image4_four
#print axioms phase5_third_upper
end W20ScalarT240.Terminal2SeventeenClosed
