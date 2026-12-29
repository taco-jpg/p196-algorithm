import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenSeventeenClosedAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenNext
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source53 (j : Fin 2) : List Nat :=
  if j.val=0 then [12,10,5,6,2,15,7,9] else [12,14,10,11,6,15,7,9]
def source54 (j : Fin 2) : List Nat :=
  if j.val=0 then [5,1,11,12,5,10,16,9] else [5,10,2,3,14,10,16,9]

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have h := a.isLt
  have choice : a.val=0 ∨ a.val=1 := by omega
  rcases choice with zero | one
  · exact Or.inl (Fin.ext zero)
  · exact Or.inr (Fin.ext one)

def out54 (w a : Nat) : Nat := w%10+(w+a)%10
def out55 (w a : Nat) : Nat := (out54 w a+1)%10+9
def out56 (w a c : Nat) : Nat := out55 w a%10+(out55 w a+c)%10
def out57 (w a c d : Nat) : Nat := (out56 w a c+1)%10+3+(out56 w a c+d)/10

theorem coordinate53 (j : Fin 2) (w a : Nat) :
    ((step 53 (source53 j++[w]) a).take 9).getD 8 0=out54 w a := by
  rcases bit_cases j with rfl | rfl <;> rfl

theorem row54_prefix (j : Fin 2) (w : Fin 19) (a : Fin 2)
    (gate : (w.val+a.val)/10=1) :
    (step 53 (source53 j++[w.val]) a.val).take 8=source54 j := by
  have checked : ∀ (j : Fin 2) (w : Fin 19) (a : Fin 2),
      (w.val+a.val)/10=1 →
      (step 53 (source53 j++[w.val]) a.val).take 8=source54 j := by
    decide +kernel
  exact checked j w a gate

theorem coordinate54 (j : Fin 2) (t b : Nat) (zero : (t+b)/10=0) :
    ((step 54 (source54 j++[t]) b).take 9).getD 8 0=(t+1)%10+9 := by
  rcases bit_cases j with rfl | rfl <;>
    change (t+1)%10+(9+(t+b)/10)%10=(t+1)%10+9 <;>
    simp only [zero,Nat.add_zero,show (9 : Nat)%10=9 from rfl]

theorem coordinate55 (u c : Nat) :
    ((step 55 [7,6,3,5,8,6,8,6,u] c).take 9).getD 8 0=
      u%10+(u+c)%10 := by rfl

theorem row56_prefix (u : Fin 19) (c : Fin 2)
    (gate : (u.val+c.val)/10=1) :
    (step 55 [7,6,3,5,8,6,8,6,u.val] c.val).take 8=
      [14,12,6,10,16,12,16,13] := by
  have checked : ∀ (u : Fin 19) (c : Fin 2),
      (u.val+c.val)/10=1 →
      (step 55 [7,6,3,5,8,6,8,6,u.val] c.val).take 8=
        [14,12,6,10,16,12,16,13] := by
    decide +kernel
  exact checked u c gate

theorem coordinate56 (v d : Nat) (hv : v≤18) (hd : d≤1) :
    ((step 56 [14,12,6,10,16,12,16,13,v] d).take 8).getD 7 0=
      (v+1)%10+3+(v+d)/10 := by
  change (v+1)%10+(13+(v+d)/10)%10=(v+1)%10+3+(v+d)/10
  have quotient : (v+d)/10≤1 := by omega
  omega

theorem early_selected (w : Fin 19) (a b c d : Fin 2)
    (gate53 : (w.val+a.val)/10=1)
    (gate54 : (out54 w.val a.val+b.val)/10=0)
    (gate55 : (out55 w.val a.val+c.val)/10=1)
    (future : out57 w.val a.val c.val d.val=7) :
    (w.val=10 ∧ a.val=1 ∧ c.val=1 ∧ out54 w.val a.val=1 ∧
      out55 w.val a.val=11 ∧ out56 w.val a.val c.val=3) ∨
    (w.val=13 ∧ a.val=0 ∧ c.val=0 ∧ out54 w.val a.val=6 ∧
      out55 w.val a.val=16 ∧ out56 w.val a.val c.val=12) := by
  have checked : ∀ (w : Fin 19) (a b c d : Fin 2),
      (w.val+a.val)/10=1 →
      (out54 w.val a.val+b.val)/10=0 →
      (out55 w.val a.val+c.val)/10=1 →
      out57 w.val a.val c.val d.val=7 →
      (w.val=10 ∧ a.val=1 ∧ c.val=1 ∧ out54 w.val a.val=1 ∧
        out55 w.val a.val=11 ∧ out56 w.val a.val c.val=3) ∨
      (w.val=13 ∧ a.val=0 ∧ c.val=0 ∧ out54 w.val a.val=6 ∧
        out55 w.val a.val=16 ∧ out56 w.val a.val c.val=12) := by
    decide +kernel
  exact checked w a b c d gate53 gate54 gate55 future

def out58 (w e : Nat) : Nat := (w+1)%10+(w+e)%10
def out59 (w e f : Nat) : Nat := out58 w e%10+3+(out58 w e+f)/10
def out60 (w e f g : Nat) : Nat := out59 w e f%10+(out59 w e f+g)%10
def out61 (w e f g h : Nat) : Nat := (out60 w e f g+1)%10+(out60 w e f g+h)/10

theorem coordinate57 (w e : Nat) :
    ((step 57 [8,9,7,8,10,10,11,w] e).take 8).getD 7 0=out58 w e := by rfl

theorem coordinate58 (x f : Nat) (hx : x≤18) (hf : f≤1) :
    ((step 58 [16,18,14,17,1,2,3,x] f).take 8).getD 7 0=
      x%10+3+(x+f)/10 := by
  change x%10+(3+(x+f)/10)%10=x%10+3+(x+f)/10
  have quotient : (x+f)/10≤1 := by omega
  omega

theorem coordinate59 (y g : Nat) :
    ((step 59 [15,16,14,13,9,3,5,y] g).take 8).getD 7 0=
      y%10+(y+g)%10 := by rfl

theorem coordinate60 (z h : Nat) (hz : z≤18) (hh : h≤1) :
    ((step 60 [11,14,10,7,9,7,10,z] h).take 7).getD 6 0=
      (z+1)%10+(z+h)/10 := by
  change (z+1)%10+(10+(z+h)/10)%10=(z+1)%10+(z+h)/10
  have quotient : (z+h)/10≤1 := by omega
  omega

theorem tail_selection (w : Fin 19) (e f g h k : Fin 2)
    (lower : 3≤w.val)
    (gate57 : (w.val+e.val)/10=0)
    (gate59 : (out59 w.val e.val f.val+g.val)/10=0)
    (gate61 : (out61 w.val e.val f.val g.val h.val+k.val)/10=1) :
    (out61 w.val e.val f.val g.val h.val=9 ∧ k.val=1) ∨
    (out61 w.val e.val f.val g.val h.val=10 ∧ w.val=7 ∧ e.val=0 ∧
      out58 w.val e.val=15 ∧ out59 w.val e.val f.val=9 ∧ g.val=0 ∧
      out60 w.val e.val f.val g.val=18) := by
  have checked : ∀ (w : Fin 19) (e f g h k : Fin 2),
      3≤w.val → (w.val+e.val)/10=0 →
      (out59 w.val e.val f.val+g.val)/10=0 →
      (out61 w.val e.val f.val g.val h.val+k.val)/10=1 →
      (out61 w.val e.val f.val g.val h.val=9 ∧ k.val=1) ∨
      (out61 w.val e.val f.val g.val h.val=10 ∧ w.val=7 ∧ e.val=0 ∧
        out58 w.val e.val=15 ∧ out59 w.val e.val f.val=9 ∧ g.val=0 ∧
        out60 w.val e.val f.val g.val=18) := by
    decide +kernel
  exact checked w e f g h k lower gate57 gate59 gate61

def row62ten (k : Fin 2) : List Nat :=
  (step 61 [7,6,8,16,16,8,10] k.val).take 7
def row63ten (k b : Fin 2) : List Nat :=
  (step 62 (row62ten k) b.val).take 7
def row64ten (k b c : Fin 2) : List Nat :=
  (step 63 (row63ten k b) c.val).take 7
def row65ten (k b c d : Fin 2) : List Nat :=
  (step 64 (row64ten k b c) d.val).take 6

theorem ten_zero65 (b c d : Fin 2)
    (gate63 : ((row63ten 0 b).getD 6 0+c.val)/10=1) :
    row65ten 0 b c d=[5,13,8,14,16,7] := by
  have checked : ∀ b c d : Fin 2,
      ((row63ten 0 b).getD 6 0+c.val)/10=1 →
      row65ten 0 b c d=[5,13,8,14,16,7] := by
    decide +kernel
  exact checked b c d gate63

theorem ten_one65 (b c d : Fin 2) :
    row65ten 1 b c d=[5,13,8,14,16,8+c.val] := by
  have checked : ∀ b c d : Fin 2,
      row65ten 1 b c d=[5,13,8,14,16,8+c.val] := by
    decide +kernel
  exact checked b c d

#print axioms early_selected
#print axioms tail_selection
#print axioms ten_zero65
#print axioms ten_one65
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenThirteenNext
