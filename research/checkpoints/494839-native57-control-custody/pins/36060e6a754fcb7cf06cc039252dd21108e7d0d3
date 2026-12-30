import P196.W20ScalarT240.Terminal5TenThirdAlgebra

/-! The complementary generic phase2 [3,9,11] fibre. The intended
next-one n13 branch is retained; the result is an exact phase5 coupling. -/
namespace W20ScalarT240.Terminal2ElevenPorts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def v3 (p b : Nat) : Nat := (p+1)%10+1+(p+b)/10
def w4 (v c : Nat) : Nat := v%10+(v+c)%10
def t5 (w d : Nat) : Nat := w%10+3+(w+d)/10

def SourcePort (p b c w t : Nat) : Prop :=
  (t=6 ∧ w=3 ∧ p=9 ∧ b=0 ∧ c=1) ∨
  (t=6 ∧ w=12 ∧ (p=4 ∨ p=13) ∧ c=0) ∨
  (t=8 ∧ w=5 ∧ p=0 ∧ c=1) ∨
  (t=8 ∧ w=5 ∧ p=9 ∧ b=1 ∧ c=1) ∨
  (t=8 ∧ w=14 ∧ (p=5 ∨ p=14) ∧ c=0)

theorem image2_three (b : Nat) (hb : b≤1) :
    step 2 [3,9,11] b=[9,13,1] := by
  have cut : (11+b)/10=1 := by omega
  change [9,9+(3+(9+(11+b)/10)/10)%10,
    1+(9+(11+b)/10)%10]=[9,13,1]
  simp only [cut]

theorem image3_three (c : Nat) (hc : c≤1) :
    step 3 [9,13,1] c=[0,7,3+c] := by
  change [0+(9+(13+(1+c)/10)/10)%10,
    4+(13+(1+c)/10)%10,2+(1+c)%10]=[0,7,3+c]
  have h0 : 0+(9+(13+(1+c)/10)/10)%10=0 := by omega
  have h1 : 4+(13+(1+c)/10)%10=7 := by omega
  have h2 : 2+(1+c)%10=3+c := by omega
  rw [h0,h1,h2]

theorem image4_three (c d : Nat) (hc : c≤1) (hd : d≤1) :
    step 4 [0,7,3+c] d=[7,10+c] := by
  change [7+(0+(7+(3+c+d)/10)/10)%10,
    (3+c)%10+(7+(3+c+d)/10)%10]=[7,10+c]
  have h0 : 7+(0+(7+(3+c+d)/10)/10)%10=7 := by omega
  have h1 : (3+c)%10+(7+(3+c+d)/10)%10=10+c := by omega
  rw [h0,h1]

theorem phase3_cut_zero (c : Nat) (hc : c≤1)
    (values : 10+c=9 ∨ 10+c=10 ∨ 10+c=14) : c=0 := by omega

theorem image2_four (p b : Nat) (hp : p≤18) (hb : b≤1) :
    step 2 [3,9,11,p] b=[9,13,1,v3 p b] := by
  have quotient : (p+b)/10≤1 := by omega
  change [9,9+(3+(9+(11+(p+b)/10)/10)/10)%10,
    1+(9+(11+(p+b)/10)/10)%10,
    (p+1)%10+(11+(p+b)/10)%10]=[9,13,1,v3 p b]
  have h1 : 9+(3+(9+(11+(p+b)/10)/10)/10)%10=13 := by omega
  have h2 : 1+(9+(11+(p+b)/10)/10)%10=1 := by omega
  have h3 : (p+1)%10+(11+(p+b)/10)%10=v3 p b := by
    unfold v3
    omega
  rw [h1,h2,h3]

theorem image3_four (v c : Nat) (cut : (v+c)/10=0) :
    step 3 [9,13,1,v] c=[0,7,3,w4 v c] := by
  change [0+(9+(13+(1+(v+c)/10)/10)/10)%10,
    4+(13+(1+(v+c)/10)/10)%10,
    2+(1+(v+c)/10)%10,v%10+(v+c)%10]=[0,7,3,w4 v c]
  simp only [cut,w4]

theorem image4_four (w d : Nat) (hw : w≤18) (hd : d≤1) :
    step 4 [0,7,3,w] d=[7,10,t5 w d] := by
  have quotient : (w+d)/10≤1 := by omega
  change [7+(0+(7+(3+(w+d)/10)/10)/10)%10,
    3+(7+(3+(w+d)/10)/10)%10,
    w%10+(3+(w+d)/10)%10]=[7,10,t5 w d]
  have h0 : 7+(0+(7+(3+(w+d)/10)/10)/10)%10=7 := by omega
  have h1 : 3+(7+(3+(w+d)/10)/10)%10=10 := by omega
  have h2 : w%10+(3+(w+d)/10)%10=t5 w d := by unfold t5; omega
  rw [h0,h1,h2]

theorem v3_lower (p b : Nat) : 1≤v3 p b := by unfold v3; omega

theorem w4_linear (v c : Nat) (gate : (v+c)/10=0) :
    w4 v c=2*v+c := by unfold w4; omega

theorem phase5_third_lower (w d : Nat)
    (lower : 2≤w) (upper : w≤18) (hd : d≤1) : 4≤t5 w d := by
  unfold t5
  by_cases small : w≤8
  · have quotient : (w+d)/10=0 := by omega
    have residue : w%10=w := Nat.mod_eq_of_lt (by omega)
    rw [quotient,residue]
    omega
  · by_cases nine : w=9
    · subst w
      omega
    · have ten : 10≤w := by omega
      have quotient : (w+d)/10=1 := by omega
      have residue : w%10=w-10 := by omega
      rw [quotient,residue]
      omega

theorem phase5_third_values (t : Nat) (lower : 4≤t)
    (values : t∈[1,3,6,8]) : t=6 ∨ t=8 := by
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at values
  omega

private theorem t5_inverse (w d : Nat)
    (lower : 2≤w) (upper : w≤18) (hd : d≤1)
    (values : t5 w d=6 ∨ t5 w d=8) :
    (t5 w d=6 ∧ (w=3 ∨ w=12)) ∨
    (t5 w d=8 ∧ (w=5 ∨ w=14)) := by
  have image : t5 w d=w%10+3+(w+d)/10 := rfl
  by_cases small : w≤8
  · have linear : t5 w d=w+3 := by omega
    rcases values with six | eight <;> omega
  · by_cases nine : w=9
    · have bound : 12≤t5 w d := by omega
      rcases values with six | eight <;> omega
    · have ten : 10≤w := by omega
      have linear : t5 w d=w-6 := by omega
      rcases values with six | eight <;> omega

private theorem v3_linear (p b : Nat) (hp : p≤18) (hb : b≤1) :
    (p≤8 ∧ v3 p b=p+2) ∨
    (p=9 ∧ v3 p b=1+b) ∨
    (10≤p ∧ v3 p b=p-7) := by
  have image : v3 p b=(p+1)%10+1+(p+b)/10 := rfl
  by_cases small : p≤8
  · exact Or.inl ⟨small,by omega⟩
  · by_cases nine : p=9
    · exact Or.inr (Or.inl ⟨nine,by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem incoming_fourth_ports (p b c d : Nat)
    (hp : p≤18) (hb : b≤1) (hc : c≤1) (hd : d≤1)
    (gate : (v3 p b+c)/10=0)
    (values : t5 (w4 (v3 p b) c) d=6 ∨ t5 (w4 (v3 p b) c) d=8) :
    SourcePort p b c (w4 (v3 p b) c) (t5 (w4 (v3 p b) c) d) := by
  have vlo := v3_lower p b
  have vhi : v3 p b+c≤9 := by omega
  have linear := w4_linear (v3 p b) c gate
  have wlo : 2≤w4 (v3 p b) c := by omega
  have whi : w4 (v3 p b) c≤18 := by omega
  have last := t5_inverse _ d wlo whi hd values
  have middle :
      (v3 p b=1 ∧ c=1 ∧ w4 (v3 p b) c=3 ∧ t5 (w4 (v3 p b) c) d=6) ∨
      (v3 p b=6 ∧ c=0 ∧ w4 (v3 p b) c=12 ∧ t5 (w4 (v3 p b) c) d=6) ∨
      (v3 p b=2 ∧ c=1 ∧ w4 (v3 p b) c=5 ∧ t5 (w4 (v3 p b) c) d=8) ∨
      (v3 p b=7 ∧ c=0 ∧ w4 (v3 p b) c=14 ∧ t5 (w4 (v3 p b) c) d=8) := by
    rcases last with last | last
    · rcases last.2 with low | high <;> omega
    · rcases last.2 with low | high <;> omega
  have first := v3_linear p b hp hb
  unfold SourcePort
  rcases first with first | first | first <;>
    rcases middle with middle | middle | middle | middle <;> omega

theorem retained_ten_selection (t a c : Nat) (values : t=6 ∨ t=8)
    (prior : Terminal5TenThird.Selection t a c) :
    (t=6 ∧ a=0 ∧ c=0) ∨ (t=8 ∧ a=0 ∧ c=1) := by
  rcases prior with p | p | p | p <;> omega

theorem source_fourth_values (p b c w t : Nat) (selected : SourcePort p b c w t) :
    p∈[0,4,5,9,13,14] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases selected with p | p | p | p | p <;> omega

#print axioms image2_three
#print axioms image3_three
#print axioms image4_three
#print axioms phase3_cut_zero
#print axioms image2_four
#print axioms image3_four
#print axioms image4_four
#print axioms v3_lower
#print axioms w4_linear
#print axioms phase5_third_lower
#print axioms phase5_third_values
#print axioms incoming_fourth_ports
#print axioms retained_ten_selection
#print axioms source_fourth_values
end W20ScalarT240.Terminal2ElevenPorts
