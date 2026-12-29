import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21FourZeroFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,4,x.val] a.val).take 5
def row23 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 x a) b.val).take 5

theorem zero_next_certificate : ∀ x : Fin 19, ∀ a b c : Fin 2,
    (x.val+a.val)/10=0 →
    ((row22 x a).getD 4 0+b.val)/10=0 →
    ((row23 x a b).getD 4 0+c.val)/10=0 →
    x.val=0 ∧ a.val=0 ∧ c.val=0 ∧
      row22 x a=[18,11,6,9,0] ∧
      row23 x a b=[16,11,8,15,9] := by
  decide +kernel

theorem moving_twenty_positive : ∀ x : Fin 19, ∀ d : Fin 2,
    1≤((step 20 [12,15,9,3,1,x.val] d.val).take 5).getD 4 0 := by
  decide +kernel

#print axioms zero_next_certificate
#print axioms moving_twenty_positive
end W20ScalarT240.Terminal21FourZeroFifth
