import P196.W20ScalarT240.Terminal13SevenNineIncomingAlgebra

namespace W20ScalarT240.Terminal13SevenElevenIncoming
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source12nine (k j i : Fin 2) (p q r s : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p,q,r,s]

def image13eight (k j i : Fin 2) (p q r s e : Nat) : List Nat :=
  (step 12 (source12nine k j i p q r s) e).take 8

private theorem bit_cases : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

theorem eighth_image_value (k j i : Fin 2) (p q r s e : Nat) :
    (image13eight k j i p q r s e).getD 7 0=
      (s+(r+(q+(p+i.val)/10)/10)/10)%10+(r+(s+e)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem eleven_source_seventh (i : Fin 2) (p q : Fin 19) (b c : Fin 2)
    (hp : p.val=4 ∨ p.val=13) (cut6 : b.val=(q.val+c.val)/10)
    (h : (q.val+(p.val+i.val)/10)%10+(p.val+b.val)%10=11) :
    q.val=7+9*b.val := by
  have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have qb : q.val≤18 := Nat.le_of_lt_succ q.isLt
  rcases hp with hp | hp
  · have low : (4+i.val)/10=0 := by omega
    have high : (4+b.val)%10=4+b.val := by omega
    rw [hp,low,Nat.add_zero,high] at h
    rcases bit_cases b with rfl | rfl <;> omega
  · have low : (13+i.val)/10=1 := by omega
    have high : (13+b.val)%10=3+b.val := by omega
    rw [hp,low,high] at h
    rcases bit_cases b with rfl | rfl <;> omega

theorem nine_source_eighth (i : Fin 2) (p q r : Fin 19) (b c d : Fin 2)
    (hp : p.val=4 ∨ p.val=13) (hq : q.val=7+9*b.val)
    (cut7 : c.val=(r.val+d.val)/10)
    (h : (r.val+(q.val+(p.val+i.val)/10)/10)%10+(q.val+c.val)%10=9) :
    r.val=2+9*c.val := by
  have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have rb : r.val≤18 := Nat.le_of_lt_succ r.isLt
  have low : (q.val+(p.val+i.val)/10)/10=b.val := by
    rw [hq]
    rcases hp with hp | hp <;> rw [hp] <;> omega
  rw [low,hq] at h
  rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> omega

theorem eighth_carry_value (k j i : Fin 2) (p q r s : Fin 19) (b c d e : Fin 2)
    (hp : p.val=4 ∨ p.val=13) (hq : q.val=7+9*b.val)
    (hr : r.val=2+9*c.val) (cut8 : d.val=(s.val+e.val)/10) :
    (image13eight k j i p.val q.val r.val s.val e.val).getD 7 0=
      (s.val+c.val)%10+(2+9*c.val+d.val)%10 := by
  have ib : i.val≤1 := Nat.le_of_lt_succ i.isLt
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have inside : (q.val+(p.val+i.val)/10)/10=b.val := by
    rw [hq]
    rcases hp with hp | hp <;> rw [hp] <;> omega
  have outside : (r.val+b.val)/10=c.val := by
    rw [hr]
    rcases bit_cases c with rfl | rfl <;> omega
  rw [eighth_image_value,inside,outside,←cut8,hr]

theorem eighth_bound (s : Nat) (c d : Fin 2) :
    (s+c.val)%10+(2+9*c.val+d.val)%10≤12 := by
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have low : (s+c.val)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have high : (2+9*c.val+d.val)%10≤3 := by
    rcases bit_cases c with rfl | rfl <;> omega
  omega

theorem eighth_twelve_select (s : Fin 19) (c d e : Fin 2)
    (cut8 : d.val=(s.val+e.val)/10)
    (h : (s.val+c.val)%10+(2+9*c.val+d.val)%10=12) :
    c.val=0 ∧ d.val=1 ∧ s.val=9 ∧ e.val=1 := by
  have sb : s.val≤18 := Nat.le_of_lt_succ s.isLt
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have low : (s.val+c.val)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have c0 : c.val=0 := by
    rcases bit_cases c with hc | hc
    · exact congrArg Fin.val hc
    · have c1 : c.val=1 := congrArg Fin.val hc
      have high : (2+9*c.val+d.val)%10≤2 := by
        rw [c1]
        rcases bit_cases d with rfl | rfl <;> decide
      omega
  simp only [c0,Nat.mul_zero,Nat.add_zero] at h
  have high : (2+d.val)%10=2+d.val := by omega
  rw [high] at h
  have mod_bound : s.val%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have d1 : d.val=1 := by omega
  have s9 : s.val=9 := by omega
  have e1 : e.val=1 := by rw [d1,s9] at cut8; omega
  exact ⟨c0,d1,s9,e1⟩

#print axioms eighth_image_value
#print axioms eleven_source_seventh
#print axioms nine_source_eighth
#print axioms eighth_carry_value
#print axioms eighth_bound
#print axioms eighth_twelve_select
end W20ScalarT240.Terminal13SevenElevenIncoming
