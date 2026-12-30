import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53SixMoving
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,10,6,x.val] a.val).take 4
def row55 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 x a) b.val).take 4
def row56 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 x a b) c.val).take 4
def row57 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 x a b c) d.val).take 3

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row55 x a b).getD 3 0+c.val)/10=1 →
  (row57 x a b c d).take 2=[8,7] ∧
  ((row57 x a b c d).getD 2 0∈[0,4] →
    (row56 x a b c=[14,12,13,0] ∨ row56 x a b c=[14,12,13,9]) ∧
    row57 x a b c d=[8,7,4])

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

/-- New whole-third6 bridge. Both old actual cut3 laws are retained, and
the complete accepted57 Seven domain supplies the final conditional gate. -/
theorem certificate : ∀ x : Fin 19, ∀ a b c d : Fin 2,
    Gate x a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal53SixMoving
