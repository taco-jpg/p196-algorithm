import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5ThreeNineFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (n : Fin 19) (a : Fin 2) : List Nat :=
  (step 5 [7,10,3,9,n.val] a.val).take 5
def row7 (n : Fin 19) (a b : Fin 2) : List Nat :=
  (step 6 (row6 n a) b.val).take 5
def row8 (n : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 7 (row7 n a b) c.val).take 5
def row9 (n : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 8 (row8 n a b c) d.val).take 4

def FifthGate (n : Fin 19) (a b c d e : Fin 2) : Prop :=
  (n.val+a.val)/10=1 →
  ((row6 n a).getD 4 0+b.val)/10=0 →
  ((row7 n a b).getD 4 0+c.val)/10=1 →
  ((row9 n a b c d).getD 3 0+e.val)/10=1 →
  n.val=9 ∨ n.val=11 ∨ n.val=12 ∨ n.val=13 ∨ n.val=14
noncomputable instance (n : Fin 19) (a b c d e : Fin 2) : Decidable (FifthGate n a b c d e) := by
  unfold FifthGate
  infer_instance

theorem fifth_certificate : ∀ n : Fin 19, ∀ a b c d e : Fin 2,
    FifthGate n a b c d e := by decide

#print axioms fifth_certificate
end W20ScalarT240.Terminal5ThreeNineFifth
