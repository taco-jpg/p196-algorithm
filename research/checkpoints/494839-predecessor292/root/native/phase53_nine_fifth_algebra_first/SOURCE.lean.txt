import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal53NineFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row54 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 53 [12,10,2,9,x.val] a.val).take 5
def row55 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 54 (row54 x a) b.val).take 5
def row56 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 55 (row55 x a b) c.val).take 5
def row57 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 x a b c) d.val).take 4

def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row54 x a).getD 4 0+b.val)/10=0 →
  ((row55 x a b).getD 4 0+c.val)/10=0 →
  (row57 x a b c d).getD 3 0∈[2,3,4,7,8,13,18] → False

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ x : Fin 19, ∀ a b c d : Fin 2, Gate x a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal53NineFifth
