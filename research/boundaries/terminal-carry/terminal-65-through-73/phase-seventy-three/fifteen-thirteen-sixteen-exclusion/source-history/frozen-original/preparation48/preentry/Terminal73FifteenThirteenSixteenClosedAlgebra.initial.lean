import P196.W20ScalarT240.Terminal73FifteenThirteenFifthAlgebra

namespace W20ScalarT240.Terminal73FifteenThirteenSixteenClosed
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have bound := a.isLt
  omega

def row78 (a b c d e : Fin 2) : List Nat :=
  (step 77 (Terminal73FifteenThirteenFifth.row77 (16 : Fin 19) a b c d) e.val).take 4

def row79 (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 a b c d e) f.val).take 4

def row80 (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 a b c d e f) g.val).take 4

theorem sixteen_row74 (a : Fin 2) :
    Terminal73FifteenThirteenFifth.row74 (16 : Fin 19) a=
      [4,6,12,8,13+a.val] := by
  unfold Terminal73FifteenThirteenFifth.row74
  rcases bit_cases a with h | h <;> simp only [h] <;> rfl

theorem sixteen_row75 (a b : Fin 2) :
    Terminal73FifteenThirteenFifth.row75 (16 : Fin 19) a b=
      [10,10,9,11,12+a.val] := by
  unfold Terminal73FifteenThirteenFifth.row75
  rw [sixteen_row74]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases b with hb | hb <;>
    simp only [ha,hb] <;> rfl

theorem sixteen_row76 (a b c : Fin 2) :
    Terminal73FifteenThirteenFifth.row76 (16 : Fin 19) a b c=
      [1,2,0,4,5+2*a.val+c.val] := by
  unfold Terminal73FifteenThirteenFifth.row76
  rw [sixteen_row75]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;>
    simp only [ha,hc] <;> rfl

theorem sixteen_row77 (a b c d : Fin 2) :
    Terminal73FifteenThirteenFifth.row77 (16 : Fin 19) a b c d=
      [3,2,4,9+2*a.val+c.val] := by
  unfold Terminal73FifteenThirteenFifth.row77
  rw [sixteen_row76]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;>
    rcases bit_cases d with hd | hd <;>
    simp only [ha,hc,hd] <;> rfl

theorem row78_fourth (a b c d e : Fin 2) :
    (row78 a b c d e).getD 3 0=
      (9+2*a.val+c.val)%10+(9+2*a.val+c.val+e.val)%10 := by
  unfold row78
  rw [sixteen_row77]
  rfl

theorem row78_small (a b c d e : Fin 2)
    (positive : a.val=1 ∨ c.val=1) :
    (row78 a b c d e).getD 3 0≤5 := by
  rw [row78_fourth]
  have ha : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have hc : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have he : e.val≤1 := Nat.le_of_lt_succ e.isLt
  rcases positive with ha1 | hc1 <;> omega

theorem row78_zero (b d : Fin 2) :
    row78 0 b 0 d 0=[7,4,8,18] := by
  simp only [row78,sixteen_row77] <;> rfl

theorem row78_one (b d : Fin 2) :
    row78 0 b 0 d 1=[7,4,9,9] := by
  simp only [row78,sixteen_row77] <;> rfl

theorem row79_zero (b d f : Fin 2) :
    row79 0 b 0 d 0 f=[8,11,12,17] := by
  unfold row79
  rw [row78_zero]
  rcases bit_cases f with h | h <;> simp only [h] <;> rfl

theorem row79_one (b d : Fin 2) :
    row79 0 b 0 d 1 1=[8,11,14,9] := by
  simp only [row79,row78_one] <;> rfl

theorem next_zero (b d f g : Fin 2) :
    row80 0 b 0 d 0 f g=[17,3,6,15+g.val] := by
  unfold row80
  rw [row79_zero]
  rcases bit_cases g with h | h <;> simp only [h] <;> rfl

theorem low78_four (l : Nat) (hl : l≤1) :
    (norm [7,4,9,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

theorem later_one (c e f g : Nat)
    (ports : Terminal73FifteenFourthPorts.LaterPorts c e f g)
    (one : c=1) : g=1 ∧ (e=1 → f=1) := by
  rcases ports with ⟨c0,e0,g0⟩ | ⟨c1,e0,g1⟩ | ⟨c1,e1,f1,g1⟩
  · omega
  · refine ⟨g1,?_⟩
    intro e1
    omega
  · exact ⟨g1,fun _ => f1⟩

#print axioms sixteen_row74
#print axioms sixteen_row75
#print axioms sixteen_row76
#print axioms sixteen_row77
#print axioms row78_fourth
#print axioms row78_small
#print axioms row78_zero
#print axioms row78_one
#print axioms row79_zero
#print axioms row79_one
#print axioms next_zero
#print axioms low78_four
#print axioms later_one
end W20ScalarT240.Terminal73FifteenThirteenSixteenClosed
