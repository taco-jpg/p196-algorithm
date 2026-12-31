import P196.W20ScalarT240.Terminal73SixteenFourthPortsAlgebra

namespace W20ScalarT240.Terminal73SixteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem third_inverse : ∀ (c : Fin 2) (w : Fin 19) (d : Fin 2),
    (step 72 [7,13,8+9*c.val,w.val] d.val).take 3=[11,12,16] →
    w.val=8 ∨ w.val=17 := by
  decide +kernel

theorem seventeen_fourth_upper : ∀ (c : Fin 2) (x : Fin 19) (a : Fin 2),
    (step 72 [7,13,8+9*c.val,17,x.val] a.val).getD 3 0≤17 := by
  decide +kernel

theorem eight_fourth (c : Fin 2) (x a : Nat) :
    (step 72 [7,13,8+9*c.val,8,x] a).getD 3 0=
      x%10+(8+(x+a)/10)%10 := by
  have cb := c.isLt
  have cases : c.val=0 ∨ c.val=1 := by omega
  rcases cases with h | h
  · have equal : c=(0 : Fin 2) := Fin.ext h
    subst c
    exact Terminal73SixteenFourthPorts.coordinate_fourth x a
  · have equal : c=(1 : Fin 2) := Fin.ext h
    subst c
    rfl

theorem low_eight_nine (c : Fin 2) (l : Nat) (hl : l≤1) :
    (norm [7,13,8+9*c.val,8,9] l).2=0 := by
  have cb := c.isLt
  have cases : c.val=0 ∨ c.val=1 := by omega
  rcases cases with h | h
  · have equal : c=(0 : Fin 2) := Fin.ext h
    subst c
    exact (Terminal73SixteenFourthPorts.low_ports
      ⟨l,Nat.lt_succ_of_le hl⟩).1
  · have equal : c=(1 : Fin 2) := Fin.ext h
    subst c
    have values : l=0 ∨ l=1 := by omega
    rcases values with rfl | rfl <;> rfl

#print axioms third_inverse
#print axioms seventeen_fourth_upper
#print axioms eight_fourth
#print axioms low_eight_nine
end W20ScalarT240.Terminal73SixteenClosed
