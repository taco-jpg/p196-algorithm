import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73FifteenEighteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The new third15 inverse keeps the old71 cut3 and fresh72 cut4 separate. -/
theorem third_inverse : ∀ (c : Fin 2) (w : Fin 19) (a : Fin 2),
    (step 72 [7,13,8+9*c.val,w.val] a.val).take 3=[11,12,15] →
    w.val=7 ∨ w.val=16 := by
  decide +kernel

private theorem seven_fourth (c : Fin 2) (x a : Nat) :
    (step 72 [7,13,8+9*c.val,7,x] a).getD 3 0=
      x%10+(7+(x+a)/10)%10 := by
  have cb := c.isLt
  have choices : c.val=0 ∨ c.val=1 := by omega
  rcases choices with h0 | h1
  · have equal : c=(0 : Fin 2) := Fin.ext h0
    subst c
    rfl
  · have equal : c=(1 : Fin 2) := Fin.ext h1
    subst c
    rfl

private theorem sixteen_fourth (c : Fin 2) (x a : Nat) :
    (step 72 [7,13,8+9*c.val,16,x] a).getD 3 0=
      (x+1)%10+(16+(x+a)/10)%10 := by
  have cb := c.isLt
  have choices : c.val=0 ∨ c.val=1 := by omega
  rcases choices with h0 | h1
  · have equal : c=(0 : Fin 2) := Fin.ext h0
    subst c
    rfl
  · have equal : c=(1 : Fin 2) := Fin.ext h1
    subst c
    rfl

theorem seven_fourth_upper (c : Fin 2) (x : Fin 19) (a : Fin 2) :
    (step 72 [7,13,8+9*c.val,7,x.val] a.val).getD 3 0≤17 := by
  rw [seven_fourth]
  have xb := x.isLt
  have ab := a.isLt
  have xm : x.val%10<10 := Nat.mod_lt _ (by decide)
  have quotient : (x.val+a.val)/10=0 ∨ (x.val+a.val)/10=1 := by omega
  rcases quotient with q0 | q1
  · rw [q0]
    change x.val%10+7≤17
    omega
  · rw [q1]
    change x.val%10+8≤17
    omega

theorem sixteen_fourth_upper (c : Fin 2) (x : Fin 19) (a : Fin 2) :
    (step 72 [7,13,8+9*c.val,16,x.val] a.val).getD 3 0≤16 := by
  rw [sixteen_fourth]
  have xb := x.isLt
  have ab := a.isLt
  have xm : (x.val+1)%10<10 := Nat.mod_lt _ (by decide)
  have quotient : (x.val+a.val)/10=0 ∨ (x.val+a.val)/10=1 := by omega
  rcases quotient with q0 | q1
  · rw [q0]
    change (x.val+1)%10+6≤16
    omega
  · rw [q1]
    change (x.val+1)%10+7≤16
    omega

#print axioms third_inverse
#print axioms seven_fourth_upper
#print axioms sixteen_fourth_upper
end W20ScalarT240.Terminal73FifteenEighteenClosed
