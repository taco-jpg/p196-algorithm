import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal9FourThirteen
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row10 (a : Fin 2) : List Nat := (step 9 [5,12,14,13] a.val).take 4
def row11 (a b : Fin 2) : List Nat := (step 10 (row10 a) b.val).take 4
def row12 (a b c : Fin 2) : List Nat := (step 11 (row11 a b) c.val).take 4
def row13 (a b c d : Fin 2) : List Nat := (step 12 (row12 a b c) d.val).take 3

def ThirteenGate (a b c d e : Fin 2) : Prop :=
  ((row11 a b).getD 3 0+c.val)/10=0 →
  ((row13 a b c d).getD 2 0+e.val)/10=0 → False
noncomputable instance (a b c d e : Fin 2) : Decidable (ThirteenGate a b c d e) := by
  unfold ThirteenGate
  infer_instance

theorem thirteen_certificate : ∀ a b c d e : Fin 2, ThirteenGate a b c d e := by decide

#print axioms thirteen_certificate
end W20ScalarT240.Terminal9FourThirteen
