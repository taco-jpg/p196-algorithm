import P196.W20ScalarT240.Terminal73TwelveIncomingAlgebra

namespace W20ScalarT240.Terminal73TwelvePredecessor
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem fourth_formula (c : Fin 2) (v b : Nat) :
    (step 71 [13,6,4+4*c.val,v] b).getD 3 0=v%10+(v+b)%10 := by
  have cb := c.isLt
  have choices : c.val=0 ∨ c.val=1 := by omega
  rcases choices with h0 | h1
  · have equal : c=(0 : Fin 2) := Fin.ext h0
    subst c
    rfl
  · have equal : c=(1 : Fin 2) := Fin.ext h1
    subst c
    rfl

theorem fourth_inverse (c : Fin 2) (v : Fin 19) (b : Fin 2) (w : Nat)
    (cut : (v.val+b.val)/10=c.val)
    (image : w=(step 71 [13,6,4+4*c.val,v.val] b.val).getD 3 0)
    (selected : w=4 ∨ w=13) :
    (w=4 ∧ v.val=2+10*c.val ∧ b.val=0) ∨
    (w=13 ∧ v.val=6+10*c.val ∧ b.val=1) := by
  rw [fourth_formula] at image
  have vb := v.isLt
  have bb := b.isLt
  have cb := c.isLt
  have quotient : v.val/10=0 ∨ v.val/10=1 := by omega
  rcases selected with h4 | h13
  · left
    refine ⟨h4,?_,?_⟩ <;> rcases quotient with q0 | q1 <;> omega
  · right
    refine ⟨h13,?_,?_⟩ <;> rcases quotient with q0 | q1 <;> omega

theorem fifth_formula (c : Fin 2) (v y b : Nat)
    (selected : v=2+10*c.val ∨ v=6+10*c.val) :
    (step 71 [13,6,4+4*c.val,v,y] b).getD 4 0=
      (y+c.val)%10+(y+b)%10 := by
  have cb := c.isLt
  have choices : c.val=0 ∨ c.val=1 := by omega
  rcases choices with h0 | h1
  · have equal : c=(0 : Fin 2) := Fin.ext h0
    subst c
    rcases selected with rfl | rfl <;> rfl
  · have equal : c=(1 : Fin 2) := Fin.ext h1
    subst c
    rcases selected with rfl | rfl <;> rfl

theorem high_fifth_inverse (v w x : Nat) (y : Fin 19) (b4 b5 : Fin 2)
    (fourth : (w=4 ∧ v=12 ∧ b4.val=0) ∨
      (w=13 ∧ v=16 ∧ b4.val=1))
    (cut : b4.val=(y.val+b5.val)/10)
    (image : x=(y.val+1)%10+(y.val+b5.val)%10)
    (target : x=0 ∨ (w=13 ∧ x=9)) :
    w=13 ∧ v=16 ∧ b4.val=1 ∧
    ((x=0 ∧ y.val=9 ∧ b5.val=1) ∨
      (x=9 ∧ y.val=14 ∧ b5.val=0)) := by
  have yb := y.isLt
  have bb := b5.isLt
  rcases fourth with low | high
  · rcases low with ⟨hw,hv,hb⟩
    rw [hb] at cut
    have small : y.val+b5.val<10 := by omega
    rw [Nat.mod_eq_of_lt small] at image
    rcases target with zero | nine
    · by_cases last : y.val=9
      · rw [last] at image
        omega
      · have smallLow : y.val+1<10 := by omega
        rw [Nat.mod_eq_of_lt smallLow] at image
        omega
    · omega
  · rcases high with ⟨hw,hv,hb⟩
    refine ⟨hw,hv,hb,?_⟩
    rw [hb] at cut
    rcases target with zero | nine
    · left
      refine ⟨zero,?_,?_⟩ <;> omega
    · right
      refine ⟨nine.2,?_,?_⟩ <;> omega

#print axioms fourth_formula
#print axioms fourth_inverse
#print axioms fifth_formula
#print axioms high_fifth_inverse
end W20ScalarT240.Terminal73TwelvePredecessor
