import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73ThirdLower
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,z.val] a.val).take 3
def row75 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 z a) b.val).take 3

theorem third_lower (z : Fin 19) (a b c : Fin 2)
    (first : (z.val+a.val)/10=1)
    (third : ((row75 z a b).getD 2 0+c.val)/10=1) :
    11≤z.val := by
  have checked : ∀ (z : Fin 19) (a b c : Fin 2),
      (z.val+a.val)/10=1 →
      ((row75 z a b).getD 2 0+c.val)/10=1 → 11≤z.val := by
    decide +kernel
  exact checked z a b c first third

#print axioms third_lower
end W20ScalarT240.Terminal73ThirdLower
