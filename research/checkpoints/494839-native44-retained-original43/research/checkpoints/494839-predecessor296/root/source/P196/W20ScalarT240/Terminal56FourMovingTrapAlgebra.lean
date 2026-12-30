import P196.W20ScalarT240.Terminal56MovingTrapAlgebra

namespace W20ScalarT240.Terminal56FourMovingTrap
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row57 (x : Fin 19) (e : Fin 2) : List Nat :=
  (step 56 [14,12,4,0,x.val] e.val).take 4

/-- Only the new third4 versus old third13 image equality is checked.
The accepted old moving-gate certificate is reused directly. -/
theorem image_identity : ∀ x : Fin 19, ∀ e : Fin 2,
    row57 x e=Terminal56MovingTrap.row57 0 x e := by
  decide +kernel

theorem certificate (x : Fin 19) (e : Fin 2)
    (third : (row57 x e).getD 2 0=4)
    (fourth : 10≤(row57 x e).getD 3 0) :
    x.val=9 ∧ e.val=1 ∧ row57 x e=[8,7,4,10] := by
  have eq := image_identity x e
  have oldThird : (Terminal56MovingTrap.row57 0 x e).getD 2 0=4 := by
    rw [←eq]
    exact third
  have oldFourth : 10≤(Terminal56MovingTrap.row57 0 x e).getD 3 0 := by
    rw [←eq]
    exact fourth
  obtain ⟨_,x9,e1,out⟩ := Terminal56MovingTrap.certificate 0 x e oldThird oldFourth
  exact ⟨x9,e1,eq.trans out⟩

theorem low_prefix_exit (l : Nat) (hl : l≤1) :
    (norm [14,12,4,0,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

#print axioms image_identity
#print axioms certificate
#print axioms low_prefix_exit
end W20ScalarT240.Terminal56FourMovingTrap
