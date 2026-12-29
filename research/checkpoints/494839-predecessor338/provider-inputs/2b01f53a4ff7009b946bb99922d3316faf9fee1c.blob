import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56MovingTrap
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row57 (i : Fin 2) (x : Fin 19) (e : Fin 2) : List Nat :=
  (step 56 [14,12,13,9*i.val,x.val] e.val).take 4

private def Gate (i : Fin 2) (x : Fin 19) (e : Fin 2) : Prop :=
  (row57 i x e).getD 2 0=4 →
  10≤(row57 i x e).getD 3 0 →
  i.val=0 ∧ x.val=9 ∧ e.val=1 ∧ row57 i x e=[8,7,4,10]

private noncomputable instance (i : Fin 2) (x : Fin 19) (e : Fin 2) :
    Decidable (Gate i x e) := by
  unfold Gate
  infer_instance

private theorem finite_gate : ∀ (i : Fin 2) (x : Fin 19) (e : Fin 2),
    Gate i x e := by decide +kernel

/-- The 76 bounded cells use the exact phase56 moving prefix. -/
theorem certificate (i : Fin 2) (x : Fin 19) (e : Fin 2)
    (third : (row57 i x e).getD 2 0=4)
    (fourth : 10≤(row57 i x e).getD 3 0) :
    i.val=0 ∧ x.val=9 ∧ e.val=1 ∧ row57 i x e=[8,7,4,10] :=
  finite_gate i x e third fourth

theorem low_prefix_exit (l : Nat) (hl : l≤1) :
    (norm [14,12,13,0,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

#print axioms certificate
#print axioms low_prefix_exit
end W20ScalarT240.Terminal56MovingTrap
