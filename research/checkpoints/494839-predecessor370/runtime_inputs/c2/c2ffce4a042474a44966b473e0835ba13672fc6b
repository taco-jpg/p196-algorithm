import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightFourteenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,13,8,14,w.val] a.val).take 5
def row67 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 w a) b.val).take 5
def row68 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 w a b) c.val).take 5
def row69 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 w a b c) d.val).take 4

private def Gate (w : Fin 19) (a b c d : Fin 2) : Prop :=
  (w.val+a.val)/10=1 →
  ((row66 w a).getD 4 0+b.val)/10=1 →
  ((row67 w a b).getD 4 0+c.val)/10=0 →
  ((row68 w a b c).getD 4 0+d.val)/10=1 →
  (row69 w a b c d).take 3=[12,10,1] →
  (row69 w a b c d).getD 3 0≤9 →
  w.val∈[16,17,18]

private noncomputable instance (w : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate w a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ w : Fin 19, ∀ a b c d : Fin 2, Gate w a b c d := by
  decide +kernel

theorem certificate (w : Fin 19) (a b c d : Fin 2)
    (first : (w.val+a.val)/10=1)
    (second : ((row66 w a).getD 4 0+b.val)/10=1)
    (third : ((row67 w a b).getD 4 0+c.val)/10=0)
    (fourth : ((row68 w a b c).getD 4 0+d.val)/10=1)
    (future : (row69 w a b c d).take 3=[12,10,1])
    (futureLow : (row69 w a b c d).getD 3 0≤9) :
    w.val∈[16,17,18] :=
  checked w a b c d first second third fourth future futureLow

#print axioms certificate
end W20ScalarT240.Terminal65ThirteenEightFourteenFifth
