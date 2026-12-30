import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73TwelveIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Fresh incoming third12 inverse, with separate old71 and fresh72 cuts. -/
theorem third_inverse : ∀ (c : Fin 2) (w : Fin 19) (a : Fin 2),
    (step 72 [7,13,8+9*c.val,w.val] a.val).take 3=[11,12,12] →
    w.val=4 ∨ w.val=13 := by
  decide +kernel

private theorem four_fourth (c : Fin 2) (x a : Nat) :
    (step 72 [7,13,8+9*c.val,4,x] a).getD 3 0=
      x%10+(4+(x+a)/10)%10 := by
  have cb := c.isLt
  have choices : c.val=0 ∨ c.val=1 := by omega
  rcases choices with h0 | h1
  · have equal : c=(0 : Fin 2) := Fin.ext h0
    subst c
    rfl
  · have equal : c=(1 : Fin 2) := Fin.ext h1
    subst c
    rfl

private theorem thirteen_fourth (c : Fin 2) (x a : Nat) :
    (step 72 [7,13,8+9*c.val,13,x] a).getD 3 0=
      (x+1)%10+(13+(x+a)/10)%10 := by
  have cb := c.isLt
  have choices : c.val=0 ∨ c.val=1 := by omega
  rcases choices with h0 | h1
  · have equal : c=(0 : Fin 2) := Fin.ext h0
    subst c
    rfl
  · have equal : c=(1 : Fin 2) := Fin.ext h1
    subst c
    rfl

theorem fourth_four_inverse (c : Fin 2) (w x : Fin 19) (a : Fin 2)
    (choices : w.val=4 ∨ w.val=13)
    (image : (step 72 [7,13,8+9*c.val,w.val,x.val] a.val).getD 3 0=4) :
    x.val=0 ∨ (w.val=13 ∧ x.val=9 ∧ a.val=1) := by
  have xb := x.isLt
  have ab := a.isLt
  have quotient : (x.val+a.val)/10=0 ∨ (x.val+a.val)/10=1 := by omega
  rcases choices with h4 | h13
  · rw [h4,four_fourth] at image
    rcases quotient with q0 | q1
    · rw [q0] at image
      change x.val%10+4=4 at image
      left
      omega
    · rw [q1] at image
      change x.val%10+5=4 at image
      omega
  · rw [h13,thirteen_fourth] at image
    rcases quotient with q0 | q1
    · rw [q0] at image
      change (x.val+1)%10+3=4 at image
      left
      omega
    · rw [q1] at image
      change (x.val+1)%10+4=4 at image
      right
      exact ⟨h13,by omega,by omega⟩

theorem fourth_eight_inverse (c : Fin 2) (w x : Fin 19) (a : Fin 2)
    (choices : w.val=4 ∨ w.val=13)
    (image : (step 72 [7,13,8+9*c.val,w.val,x.val] a.val).getD 3 0=8) :
    x.val=4 ∨ x.val=13 := by
  have xb := x.isLt
  have ab := a.isLt
  have quotient : (x.val+a.val)/10=0 ∨ (x.val+a.val)/10=1 := by omega
  rcases choices with h4 | h13
  · rw [h4,four_fourth] at image
    rcases quotient with q0 | q1
    · rw [q0] at image
      change x.val%10+4=8 at image
      left
      omega
    · rw [q1] at image
      change x.val%10+5=8 at image
      right
      omega
  · rw [h13,thirteen_fourth] at image
    rcases quotient with q0 | q1
    · rw [q0] at image
      change (x.val+1)%10+3=8 at image
      left
      omega
    · rw [q1] at image
      change (x.val+1)%10+4=8 at image
      right
      omega

#print axioms third_inverse
#print axioms fourth_four_inverse
#print axioms fourth_eight_inverse
end W20ScalarT240.Terminal73TwelveIncoming
