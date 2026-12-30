import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25ElevenFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (j a : Fin 2) : List Nat :=
  (step 25 [8,12,11,10+j.val] a.val).take 4
def row27 (j a b : Fin 2) : List Nat :=
  (step 26 (row26 j a) b.val).take 4
def row28 (j a b c : Fin 2) : List Nat :=
  (step 27 (row27 j a b) c.val).take 4
def row29 (j a b c d : Fin 2) : List Nat :=
  (step 28 (row28 j a b c) d.val).take 3

/-- The four suffix bits remain independent. Phase28 consumes one head. -/
theorem rows_certificate : ∀ j a b c d : Fin 2,
    row26 j a=[17,5,4,1+2*j.val+a.val] ∧
    row27 j a b=[14,13,9,5+2*j.val+a.val] ∧
    row28 j a b c=[9,7,9,11+4*j.val+2*a.val+c.val] ∧
    row29 j a b c d=[17,17,(11+4*j.val+2*a.val+c.val)%10] := by
  decide +kernel

theorem second_seventeen (j a b c d : Fin 2) :
    (row29 j a b c d).getD 1 0=17 := by
  rw [(rows_certificate j a b c d).2.2.2]
  rfl

#print axioms rows_certificate
#print axioms second_seventeen
end W20ScalarT240.Terminal25ElevenFourth
