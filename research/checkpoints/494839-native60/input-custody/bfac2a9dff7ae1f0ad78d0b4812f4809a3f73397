import P196.W20ScalarT240.Terminal2SeventeenClosedAlgebra
import P196.W20ScalarT240.Terminal5TenThirdAlgebra

/-! Incoming fourth-column ports for actual phase2 [3,9,15].
The new finite implication retains all three cut4 inlets. -/
namespace W20ScalarT240.Terminal2FifteenPorts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def v3 (p b : Nat) : Nat := (p+1)%10+5+(p+b)/10
abbrev w4 := Terminal2SeventeenClosed.w4
def t5 (w d : Nat) : Nat := (w+1)%10+2+(w+d)/10

theorem image2_three (b : Nat) (hb : b≤1) :
    step 2 [3,9,15] b=[9,13,5] := by
  have quotient : (15+b)/10=1 := by omega
  change [9,9+(3+(9+(15+b)/10)/10)%10,
    5+(9+(15+b)/10)%10]=[9,13,5]
  simp only [quotient]

theorem image3_three (c : Nat) (hc : c≤1) :
    step 3 [9,13,5] c=[0,7,11+c] := by
  change [0+(9+(13+(5+c)/10)/10)%10,
    4+(13+(5+c)/10)%10,6+(5+c)%10]=[0,7,11+c]
  have h0 : 0+(9+(13+(5+c)/10)/10)%10=0 := by omega
  have h1 : 4+(13+(5+c)/10)%10=7 := by omega
  have h2 : 6+(5+c)%10=11+c := by omega
  rw [h0,h1,h2]

theorem image4_three (d : Nat) (hd : d≤1) :
    step 4 [0,7,12] d=[7,10] := by
  have quotient : (12+d)/10=1 := by omega
  change [7+(0+(7+(12+d)/10)/10)%10,
    2+(7+(12+d)/10)%10]=[7,10]
  simp only [quotient]

theorem image2_four (p b : Nat) (hp : p≤18) (hb : b≤1) :
    step 2 [3,9,15,p] b=[9,13,5,v3 p b] := by
  have quotient : (p+b)/10≤1 := by omega
  change [9,9+(3+(9+(15+(p+b)/10)/10)/10)%10,
    5+(9+(15+(p+b)/10)/10)%10,
    (p+1)%10+(15+(p+b)/10)%10]=[9,13,5,v3 p b]
  have h1 : 9+(3+(9+(15+(p+b)/10)/10)/10)%10=13 := by omega
  have h2 : 5+(9+(15+(p+b)/10)/10)%10=5 := by omega
  have h3 : (p+1)%10+(15+(p+b)/10)%10=v3 p b := by
    unfold v3
    omega
  rw [h1,h2,h3]

theorem phase3_fourth_upper (p b : Nat) (hp : p≤18) (hb : b≤1) :
    v3 p b≤15 := by
  have quotient : (p+b)/10≤1 := by omega
  unfold v3
  omega

theorem image3_four (v c : Nat) (cut : (v+c)/10=1) :
    step 3 [9,13,5,v] c=[0,7,12,w4 v c] := by
  change [0+(9+(13+(5+(v+c)/10)/10)/10)%10,
    4+(13+(5+(v+c)/10)/10)%10,
    6+(5+(v+c)/10)%10,v%10+(v+c)%10]=[0,7,12,w4 v c]
  simp only [cut,w4,Terminal2SeventeenClosed.w4]

theorem image4_four (w d : Nat) (hw : w≤18) (hd : d≤1) :
    step 4 [0,7,12,w] d=[7,10,t5 w d] := by
  have quotient : (w+d)/10≤1 := by omega
  change [7+(0+(7+(12+(w+d)/10)/10)/10)%10,
    2+(7+(12+(w+d)/10)/10)%10,
    (w+1)%10+(12+(w+d)/10)%10]=[7,10,t5 w d]
  have h0 : 7+(0+(7+(12+(w+d)/10)/10)/10)%10=7 := by omega
  have h1 : 2+(7+(12+(w+d)/10)/10)%10=10 := by omega
  have h2 : (w+1)%10+(12+(w+d)/10)%10=t5 w d := by unfold t5; omega
  rw [h0,h1,h2]

theorem phase5_third_lower (w d : Nat) : 2≤t5 w d := by
  unfold t5
  omega

def IncomingPort (p b c d : Nat) : Prop :=
  (t5 (w4 (v3 p b) c) d=3 ∧
    (((p=3 ∨ p=12) ∧ v3 p b=9 ∧ w4 (v3 p b) c=9 ∧ c=1 ∧ d=1) ∨
     ((p=4 ∨ p=13) ∧ v3 p b=10 ∧ w4 (v3 p b) c=0 ∧ c=0) ∨
     ((p=8 ∨ p=17) ∧ v3 p b=14 ∧ w4 (v3 p b) c=9 ∧ c=1 ∧ d=1))) ∨
  (t5 (w4 (v3 p b) c) d=6 ∧ (p=5 ∨ p=14) ∧
    v3 p b=11 ∧ w4 (v3 p b) c=3 ∧ c=1) ∨
  (t5 (w4 (v3 p b) c) d=8 ∧ (p=6 ∨ p=15) ∧
    v3 p b=12 ∧ w4 (v3 p b) c=5 ∧ c=1)

instance (p b c d : Nat) : Decidable (IncomingPort p b c d) := by
  unfold IncomingPort
  infer_instance

theorem incoming_port_gate :
    ∀ p : Fin 19, ∀ b c d : Fin 2,
      (v3 p.val b.val+c.val)/10=1 →
      t5 (w4 (v3 p.val b.val) c.val) d.val∈[3,6,8] →
      IncomingPort p.val b.val c.val d.val := by
  intro p b c d
  have pp : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 ∨ p.val=4 ∨ p.val=5 ∨ p.val=6 ∨ p.val=7 ∨ p.val=8 ∨ p.val=9 ∨ p.val=10 ∨ p.val=11 ∨ p.val=12 ∨ p.val=13 ∨ p.val=14 ∨ p.val=15 ∨ p.val=16 ∨ p.val=17 ∨ p.val=18 := by
    have bound := p.isLt
    omega
  have bb : b.val=0 ∨ b.val=1 := by
    have bound := b.isLt
    omega
  have cc : c.val=0 ∨ c.val=1 := by
    have bound := c.isLt
    omega
  have dd : d.val=0 ∨ d.val=1 := by
    have bound := d.isLt
    omega
  rcases pp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;>
    rcases bb with hb | hb <;>
    rcases cc with hc | hc <;>
    rcases dd with hd | hd <;>
    simp only [hp,hb,hc,hd] <;>
    decide

theorem incoming_source_values (p b c d : Nat) (port : IncomingPort p b c d) :
    p∈[3,4,5,6,8,12,13,14,15,17] := by
  simp only [List.mem_cons,List.mem_singleton]
  rcases port with three | six | eight
  · rcases three.2 with first | second | third
    · rcases first.1 with h | h <;> omega
    · rcases second.1 with h | h <;> omega
    · rcases third.1 with h | h <;> omega
  · rcases six.2.1 with h | h <;> omega
  · rcases eight.2.1 with h | h <;> omega

#print axioms image2_three
#print axioms image3_three
#print axioms image4_three
#print axioms image2_four
#print axioms phase3_fourth_upper
#print axioms image3_four
#print axioms image4_four
#print axioms phase5_third_lower
#print axioms incoming_port_gate
#print axioms incoming_source_values
end W20ScalarT240.Terminal2FifteenPorts
