import P196.W20ScalarT240.Terminal2FifteenPortsAlgebra

/-! One more actual incoming column removes three fourth-column ports.
The scalar proof is symbolic; no accepted finite classifier is rerun. -/
namespace W20ScalarT240.Terminal2FifteenFifth
open Terminal76Boundary Terminal2FifteenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def x3 (p z b : Nat) : Nat :=
  (z+(p+1)/10)%10+(p+(z+b)/10)%10

def y4 (v x c : Nat) : Nat := (x+v/10)%10+(x+c)%10

theorem source_last_bound (p z b : Nat)
    (selected : p=3 ∨ p=12 ∨ p=17) (hz : z≤18) (hb : b≤1) :
    x3 p z b≤17 := by
  have quotient : (z+b)/10≤1 := by omega
  rcases selected with rfl | rfl | rfl <;> unfold x3 <;> omega

theorem bad_port_shape (p b c d : Nat)
    (selected : p=3 ∨ p=12 ∨ p=17)
    (port : IncomingPort p b c d) :
    c=1 ∧ d=1 ∧ w4 (v3 p b) c=9 ∧ t5 (w4 (v3 p b) c) d=3 := by
  rcases port with three | six | eight
  · rcases three.2 with first | second | third
    · exact ⟨first.2.2.2.1,first.2.2.2.2,first.2.2.1,three.1⟩
    · rcases selected with h | h | h <;>
        rcases second.1 with h2 | h2 <;> omega
    · exact ⟨third.2.2.2.1,third.2.2.2.2,third.2.2.1,three.1⟩
  · rcases selected with h | h | h <;>
      rcases six.2.1 with h2 | h2 <;> omega
  · rcases selected with h | h | h <;>
      rcases eight.2.1 with h2 | h2 <;> omega

theorem image2_five (p z b : Nat)
    (hp : p≤18) (hz : z≤18) (hb : b≤1) :
    step 2 [3,9,15,p,z] b=
      [9,13,5,v3 p ((z+b)/10),x3 p z b] := by
  have qz : (z+b)/10≤1 := by omega
  have qp : (p+(z+b)/10)/10≤1 := by omega
  change [9,
    9+(3+(9+(15+(p+(z+b)/10)/10)/10)/10)%10,
    5+(9+(15+(p+(z+b)/10)/10)/10)%10,
    (p+1)%10+(15+(p+(z+b)/10)/10)%10,
    (z+(p+1)/10)%10+(p+(z+b)/10)%10]=
      [9,13,5,v3 p ((z+b)/10),x3 p z b]
  have h1 : 9+(3+(9+(15+(p+(z+b)/10)/10)/10)/10)%10=13 := by omega
  have h2 : 5+(9+(15+(p+(z+b)/10)/10)/10)%10=5 := by omega
  have h3 : (p+1)%10+(15+(p+(z+b)/10)/10)%10=v3 p ((z+b)/10) := by
    unfold v3
    omega
  rw [h1,h2,h3] <;> rfl

theorem image3_five (v x c : Nat)
    (gate4 : (x+c)/10=1) (gate3 : (v+1)/10=1) :
    step 3 [9,13,5,v,x] c=[0,7,12,w4 v 1,y4 v x c] := by
  change [0+(9+(13+(5+(v+(x+c)/10)/10)/10)/10)%10,
    4+(13+(5+(v+(x+c)/10)/10)/10)%10,
    6+(5+(v+(x+c)/10)/10)%10,
    v%10+(v+(x+c)/10)%10,(x+v/10)%10+(x+c)%10]=
      [0,7,12,w4 v 1,y4 v x c]
  simp only [gate4,gate3,w4,Terminal2SeventeenClosed.w4,y4]

theorem middle_last_bound (v x c : Nat)
    (hv : v≤15) (hx : x≤17) (hc : c≤1) (gate : (x+c)/10=1) :
    y4 v x c≤16 := by
  have vl : v/10≤1 := by omega
  have xl : 9≤x := by omega
  by_cases nine : x=9
  · have cone : c=1 := by omega
    unfold y4
    rw [nine,cone]
    omega
  · have ten : 10≤x := by omega
    have first : (x+v/10)%10=x+v/10-10 := by omega
    have second : (x+c)%10=x+c-10 := by omega
    unfold y4
    rw [first,second]
    omega

theorem image4_five (y d : Nat) (gate : (y+d)/10=1) :
    step 4 [0,7,12,9,y] d=[7,10,3,(y+1)%10] := by
  change [7+(0+(7+(12+(9+(y+d)/10)/10)/10)/10)%10,
    2+(7+(12+(9+(y+d)/10)/10)/10)%10,
    0+(12+(9+(y+d)/10)/10)%10,
    (y+1)%10+(9+(y+d)/10)%10]=[7,10,3,(y+1)%10]
  simp only [gate] <;> rfl

theorem final_last_bound (y d : Nat)
    (hy : y≤16) (hd : d≤1) (gate : (y+d)/10=1) :
    (y+1)%10≤7 := by
  have lower : 9≤y := by omega
  have quotient : (y+1)/10=1 := by omega
  omega

theorem selected_three_inlet (a c : Nat) (port : Terminal5TenThird.Selection 3 a c) :
    a=1 := by
  rcases port with one | three | six | eight <;> omega

#print axioms source_last_bound
#print axioms bad_port_shape
#print axioms image2_five
#print axioms image3_five
#print axioms middle_last_bound
#print axioms image4_five
#print axioms final_last_bound
#print axioms selected_three_inlet
end W20ScalarT240.Terminal2FifteenFifth
