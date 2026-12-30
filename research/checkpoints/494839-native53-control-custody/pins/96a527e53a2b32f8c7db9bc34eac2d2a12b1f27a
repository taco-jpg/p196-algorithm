import P196.W20ScalarT240.Terminal73ThirteenSelectedClosedAlgebra

namespace W20ScalarT240.Terminal73ThirteenIncomingClosed
open Terminal76Boundary Terminal73ThirteenSelectedClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have h := a.isLt
  omega

theorem coordinate72_three (c : Fin 2) (w k : Nat) :
    (step 72 [7,13,8+9*c.val,w] k).getD 2 0=
      (w+c.val)%10+(8+9*c.val+(w+k)/10)%10 := by
  rcases bit_cases c with h | h <;> simp only [h] <;> rfl

theorem fourth72_inverse (c w k : Nat)
    (hc : c≤1) (hw : w≤18) (hk : k≤1)
    (image : 13=(w+c)%10+(8+9*c+(w+k)/10)%10) :
    w=5 ∨ w=14 := by
  have quotientBound : (w+k)/10≤1 := by omega
  have quotientCases : (w+k)/10=0 ∨ (w+k)/10=1 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  rcases hcCases with rfl | rfl
  · rcases quotientCases with hq | hq
    · rw [hq] at image
      change 13=w%10+8 at image
      omega
    · rw [hq] at image
      change 13=w%10+9 at image
      omega
  · rcases quotientCases with hq | hq
    · rw [hq] at image
      change 13=(w+1)%10+7 at image
      omega
    · rw [hq] at image
      change 13=(w+1)%10+8 at image
      omega

theorem coordinate72_four (c : Fin 2) (w x k : Nat) :
    (step 72 [7,13,8+9*c.val,w,x] k).getD 3 0=
      (x+(w+c.val)/10)%10+(w+(x+k)/10)%10 := by
  rcases bit_cases c with h | h <;> simp only [h] <;> rfl

theorem fourth73_bounds (c w x k : Nat)
    (hc : c≤1) (hx : x≤18) (hk : k≤1) (hw : w=5 ∨ w=14) :
    4≤(x+(w+c)/10)%10+(w+(x+k)/10)%10 ∧
      (x+(w+c)/10)%10+(w+(x+k)/10)%10≤15 := by
  have quotientBound : (x+k)/10≤1 := by omega
  have quotientCases : (x+k)/10=0 ∨ (x+k)/10=1 := by omega
  rcases hw with rfl | rfl
  · have carry : (5+c)/10=0 := by omega
    have remainderBound := Nat.mod_lt x (by decide : 0<10)
    rcases quotientCases with hq | hq
    · rw [carry,hq]
      change 4≤x%10+5 ∧ x%10+5≤15
      omega
    · rw [carry,hq]
      change 4≤x%10+6 ∧ x%10+6≤15
      omega
  · have carry : (14+c)/10=1 := by omega
    have remainderBound := Nat.mod_lt (x+1) (by decide : 0<10)
    rcases quotientCases with hq | hq
    · rw [carry,hq]
      change 4≤(x+1)%10+4 ∧ (x+1)%10+4≤15
      omega
    · rw [carry,hq]
      change 4≤(x+1)%10+5 ∧ (x+1)%10+5≤15
      omega

theorem fifteen_row74 (a : Fin 2) :
    row74 (15 : Fin 19) a=[4,6,8,11+a.val] := by
  unfold row74
  rcases bit_cases a with h | h <;> simp only [h] <;> rfl

theorem fifteen_row75 (a b : Fin 2) :
    row75 (15 : Fin 19) a b=[10,10,14,10+a.val] := by
  rw [row75,fifteen_row74]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases b with hb | hb <;> simp only [ha,hb] <;> rfl

theorem fifteen_row76 (a b c : Fin 2) :
    row76 (15 : Fin 19) a b c=[1,2,10,1+2*a.val+c.val] := by
  rw [row76,fifteen_row75]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;> simp only [ha,hc] <;> rfl

theorem fifteen_row77 (a b c d : Fin 2) :
    row77 (15 : Fin 19) a b c d=[3,3,2+2*a.val+c.val] := by
  rw [row77,fifteen_row76]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;>
    rcases bit_cases d with hd | hd <;> simp only [ha,hc,hd] <;> rfl

theorem fifteen_row78 (a b c d e : Fin 2) :
    row78 (15 : Fin 19) a b c d e=[7,6,4+4*a.val+2*c.val+e.val] := by
  rw [row78,fifteen_row77]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;>
    rcases bit_cases e with he | he <;> simp only [ha,hc,he] <;> rfl

theorem fifteen_row79 (a b c d e f : Fin 2) :
    row79 (15 : Fin 19) a b c d e f=
      [8,13,(4+4*a.val+2*c.val+e.val)%10+
        (6+(4+4*a.val+2*c.val+e.val+f.val)/10)%10] := by
  rw [row79,fifteen_row78]
  rcases bit_cases a with ha | ha <;>
    rcases bit_cases c with hc | hc <;>
    rcases bit_cases e with he | he <;>
    rcases bit_cases f with hf | hf <;> simp only [ha,hc,he,hf] <;> rfl

theorem ordinary79_pair (t : Nat) (g : Fin 2) (ht : t≤18) :
    (step 79 [8,13,t] g.val).take 2=
      [17,6+(t+g.val)/10] := by
  have gb : g.val≤1 := Nat.le_of_lt_succ g.isLt
  change [8+(8+(13+(t+g.val)/10)/10)%10,
    3+(13+(t+g.val)/10)%10]=[17,6+(t+g.val)/10]
  have first : 8+(8+(13+(t+g.val)/10)/10)%10=17 := by omega
  have second : 3+(13+(t+g.val)/10)%10=6+(t+g.val)/10 := by omega
  rw [first,second]

theorem fifteen_no_next_pair (a b c d e f g : Fin 2) :
    ¬ ((row80 (15 : Fin 19) a b c d e f g).take 2=[17,3] ∨
       (row80 (15 : Fin 19) a b c d e f g).take 2=[17,12]) := by
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have gb : g.val≤1 := Nat.le_of_lt_succ g.isLt
  let x := 4+4*a.val+2*c.val+e.val
  let t := x%10+(6+(x+f.val)/10)%10
  have xb : x≤11 := by dsimp [x]; omega
  have quotient : (x+f.val)/10≤1 := by omega
  have digit : (6+(x+f.val)/10)%10≤7 := by
    have small : 6+(x+f.val)/10<10 := by omega
    rw [Nat.mod_eq_of_lt small]
    omega
  have tb : t≤16 := by dsimp [t]; omega
  have q79 : row79 (15 : Fin 19) a b c d e f=[8,13,t] :=
    fifteen_row79 a b c d e f
  have pair : (row80 (15 : Fin 19) a b c d e f g).take 2=
      [17,6+(t+g.val)/10] := by
    rw [row80,q79,List.take_take,Nat.min_eq_left (by decide : 2≤3)]
    exact ordinary79_pair t g (by omega)
  intro next
  rcases next with three | twelve
  · have value := congrArg (fun q : List Nat => q.getD 1 0) (pair.symm.trans three)
    change 6+(t+g.val)/10=3 at value
    omega
  · have value := congrArg (fun q : List Nat => q.getD 1 0) (pair.symm.trans twelve)
    change 6+(t+g.val)/10=12 at value
    omega

#print axioms coordinate72_three
#print axioms fourth72_inverse
#print axioms coordinate72_four
#print axioms fourth73_bounds
#print axioms fifteen_row74
#print axioms fifteen_row75
#print axioms fifteen_row76
#print axioms fifteen_row77
#print axioms fifteen_row78
#print axioms fifteen_row79
#print axioms ordinary79_pair
#print axioms fifteen_no_next_pair
end W20ScalarT240.Terminal73ThirteenIncomingClosed
