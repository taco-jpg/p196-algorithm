import P196.W20ScalarT240.Terminal9FourTenProfileDefinitions
import P196.W20ScalarT240.Terminal17ThreeFutureAlgebra

namespace W20ScalarT240.Terminal9FourTenLateTail
open ExceptionalPrefix Terminal76Boundary Terminal9FourTenProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def tailThird (v h : Nat) : Nat :=
  (v+1)%10+(14+(v+h)/10)%10

def TailRows (B C : List Nat) (i : Nat) : Prop :=
  (B=[17,11,14,10] ∧ C=[10,7,6]) ∨
  (B=[17,11,14,12] ∧ C=[10,7,8] ∧ i=1) ∨
  (B=[17,11,14,13] ∧ C=[10,7,9] ∧ i=0)

private theorem bit_cases (a : Fin 2) : a=0 ∨ a=1 := by
  have bound := a.isLt
  by_cases h : a.val=0
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by omega))

theorem row11_selected (p : Fin 19) (a b : Fin 2)
    (sel : (p.val=11 ∧ a.val=0) ∨ (p.val=15 ∧ a.val=1)) :
    row11 p a b=[1,7,6,3,5] := by
  rcases sel with ⟨hp,ha⟩ | ⟨hp,ha⟩
  · have ep : p=(11 : Fin 19) := Fin.ext hp
    have ea : a=(0 : Fin 2) := Fin.ext ha
    subst p
    subst a
    rcases bit_cases b with rfl | rfl <;> decide +kernel
  · have ep : p=(15 : Fin 19) := Fin.ext hp
    have ea : a=(1 : Fin 2) := Fin.ext ha
    subst p
    subst a
    rcases bit_cases b with rfl | rfl <;> decide +kernel

private theorem step11_small (c : Fin 2) :
    (step 11 [1,7,6,3,5] c.val).take 5=[3,14,12,6,10+c.val] := by
  rcases bit_cases c with rfl | rfl <;> decide +kernel

private theorem step12_small (c d : Fin 2) :
    (step 12 [3,14,12,6,10+c.val] d.val).take 4=[8,8,9,7+c.val] := by
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases d with rfl | rfl <;> decide +kernel

private theorem step13_small (c e : Fin 2) :
    (step 13 [8,8,9,7+c.val] e.val).take 4=[17,16,18,14+2*c.val+e.val] := by
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases e with rfl | rfl <;> decide +kernel

private theorem step14_small (c e f : Fin 2) :
    (step 14 [17,16,18,14+2*c.val+e.val] f.val).take 4=[8,15,16,14+2*c.val+e.val] := by
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases e with rfl | rfl <;>
    rcases bit_cases f with rfl | rfl <;> decide +kernel

private theorem step15_small (c e g : Fin 2) :
    (step 15 [8,15,16,14+2*c.val+e.val] g.val).take 4=[17,11,14,9+4*c.val+2*e.val+g.val] := by
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases e with rfl | rfl <;>
    rcases bit_cases g with rfl | rfl <;> decide +kernel

private theorem step16_small (c e g h : Fin 2) :
    (step 16 [17,11,14,9+4*c.val+2*e.val+g.val] h.val).take 3=
      [10,7,tailThird (9+4*c.val+2*e.val+g.val) h.val] := by
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases e with rfl | rfl <;>
    rcases bit_cases g with rfl | rfl <;> rcases bit_cases h with rfl | rfl <;> decide +kernel

theorem columns_certificate (p : Fin 19) (a b c d e f g h : Fin 2)
    (sel : (p.val=11 ∧ a.val=0) ∨ (p.val=15 ∧ a.val=1)) :
    row16 p a b c d e f g=[17,11,14,9+4*c.val+2*e.val+g.val] ∧
    row17 p a b c d e f g h=[10,7,tailThird (9+4*c.val+2*e.val+g.val) h.val] := by
  have q11 := row11_selected p a b sel
  have q12 : row12 p a b c=[3,14,12,6,10+c.val] := by
    simpa only [row12,q11] using step11_small c
  have q13 : row13 p a b c d=[8,8,9,7+c.val] := by
    simpa only [row13,q12] using step12_small c d
  have q14 : row14 p a b c d e=[17,16,18,14+2*c.val+e.val] := by
    simpa only [row14,q13] using step13_small c e
  have q15 : row15 p a b c d e f=[8,15,16,14+2*c.val+e.val] := by
    simpa only [row15,q14] using step14_small c e f
  have q16 : row16 p a b c d e f g=[17,11,14,9+4*c.val+2*e.val+g.val] := by
    simpa only [row16,q15] using step15_small c e g
  have q17 : row17 p a b c d e f g h=[10,7,tailThird (9+4*c.val+2*e.val+g.val) h.val] := by
    simpa only [row17,q16] using step16_small c e g h
  exact ⟨q16,q17⟩

theorem tail_certificate (c e g h i : Fin 2) :
    Terminal17ThreeFuture.SevenProfile
      (tailThird (9+4*c.val+2*e.val+g.val) h.val) i.val →
    ¬(9+4*c.val+2*e.val+g.val=9 ∧ h.val=0 ∧ i.val=0) →
    TailRows [17,11,14,9+4*c.val+2*e.val+g.val]
      [10,7,tailThird (9+4*c.val+2*e.val+g.val) h.val] i.val := by
  rcases bit_cases c with rfl | rfl <;> rcases bit_cases e with rfl | rfl <;>
    rcases bit_cases g with rfl | rfl <;> rcases bit_cases h with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;>
    unfold Terminal17ThreeFuture.SevenProfile TailRows tailThird <;> decide +kernel

#print axioms row11_selected
#print axioms columns_certificate
#print axioms tail_certificate
end W20ScalarT240.Terminal9FourTenLateTail
