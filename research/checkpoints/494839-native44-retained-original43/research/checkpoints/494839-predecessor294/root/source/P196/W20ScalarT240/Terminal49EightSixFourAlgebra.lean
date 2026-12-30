import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.OuterJoint53To61Finite

namespace W20ScalarT240.Terminal49EightSixFour
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,8,6,4,z.val] a.val).take 5
def row51 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 z a) b.val).take 5
def row52 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 z a b) c.val).take 5
def row53 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 z a b c) d.val).take 4

def Gate (z : Fin 19) (a b c d : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row51 z a b).getD 2 0+
    ((row51 z a b).getD 3 0+((row51 z a b).getD 4 0+c.val)/10)/10)/10=1 →
  (row50 z a).take 2=[0,17] →
  (row51 z a b).take 2=[6,8] →
  (row52 z a b c).take 2=[13,17] →
  OuterJoint53To61.JointPair ((row53 z a b c d).getD 1 0)
    ((row53 z a b c d).getD 2 0) →
  row53 z a b c d=[12,10,7,14]

set_option synthInstance.maxSize 16384 in
private noncomputable instance (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate z a b c d) := by
  unfold Gate OuterJoint53To61.JointPair OuterJoint53To61.third10 OuterJoint53To61.third14
  infer_instance

/-- New fifth-column implication. All four suffix bits stay distinct. -/
theorem certificate : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate z a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal49EightSixFour
