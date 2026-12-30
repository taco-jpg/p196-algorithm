import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61EightTwelveEighteen
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (a : Fin 2) : List Nat :=
  (step 61 [7,8,12,18] a.val).take 4
def row63 (a b : Fin 2) : List Nat := (step 62 (row62 a) b.val).take 4
def row64 (a b c : Fin 2) : List Nat := (step 63 (row63 a b) c.val).take 4
def row65 (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 a b c) d.val).take 2

/-- Corrected generic61 cascade, independent of the retired phase57-one caller. -/
theorem certificate : ∀ a b c d : Fin 2,
    row62 a=[15,17,5,17+a.val] ∧
    row63 a b=[7,14,13,13+a.val] ∧
    row64 a b c=[15,9,8,7+2*a.val+c.val] ∧
    row65 a b c d=[5,18] := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal61EightTwelveEighteen
