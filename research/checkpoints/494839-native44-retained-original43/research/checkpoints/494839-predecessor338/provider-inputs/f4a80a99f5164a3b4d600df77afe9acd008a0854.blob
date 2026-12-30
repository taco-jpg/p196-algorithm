import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal57SevenClosed
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row57 (x y : Fin 19) (d : Fin 2) : List Nat :=
  (step 56 [14,12,x.val,y.val] d.val).take 3

def SourceProfile (x y d : Nat) : Prop :=
  (x=4 ∧ y=0) ∨ (x=13 ∧ y=0) ∨ (x=13 ∧ y=9 ∧ d=1)

private noncomputable instance (x y d : Nat) :
    Decidable (SourceProfile x y d) := by
  unfold SourceProfile
  infer_instance

private def Gate (x y : Fin 19) (d : Fin 2) : Prop :=
  (row57 x y d).take 2=[8,7] →
  ((row57 x y d).getD 2 0=0 ∨ (row57 x y d).getD 2 0=4) →
  SourceProfile x.val y.val d.val ∧ row57 x y d=[8,7,4]

private noncomputable instance (x y : Fin 19) (d : Fin 2) :
    Decidable (Gate x y d) := by
  unfold Gate
  infer_instance

/-- A new 19*19*2 inverse window. No older finite classifier is replayed. -/
private theorem finite_gate : ∀ x y : Fin 19, ∀ d : Fin 2, Gate x y d := by
  decide +kernel

theorem certificate (x y : Fin 19) (d : Fin 2)
    (pair : (row57 x y d).take 2=[8,7])
    (third : (row57 x y d).getD 2 0=0 ∨ (row57 x y d).getD 2 0=4) :
    SourceProfile x.val y.val d.val ∧ row57 x y d=[8,7,4] :=
  finite_gate x y d pair third

#print axioms SourceProfile
#print axioms certificate
end W20ScalarT240.Terminal57SevenClosed
