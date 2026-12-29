import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69OneZeroSmall
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row70 (w : Fin 9) (a : Fin 2) : List Nat :=
  (step 69 [12,10,1,0,w.val] a.val).take 5
def row71 (w : Fin 9) (a b : Fin 2) : List Nat :=
  (step 70 (row70 w a) b.val).take 5
def row72 (w : Fin 9) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 w a b) c.val).take 5
def row73 (w : Fin 9) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 w a b c) d.val).take 4

/-- A new small fifth-column calculation. No accepted classifier is replayed. -/
theorem small_fifth : ∀ (w : Fin 9) (a b c d : Fin 2),
    (row73 w a b c d).getD 2 0≠14 →
    w.val=4 ∧ a.val=1 ∧
    row70 w a=[5,1,3,0,9] ∧
    row71 w a b=[13,6,4,3,9+b.val] ∧
    ((b.val=0 ∧ c.val=1) ∨ b.val=1) ∧
    (row73 w a b c d).take 3=[11,12,15] ∧
    (row73 w a b c d).getD 3 0∈[7,8,16,17] := by
  decide +kernel

#print axioms small_fifth
end W20ScalarT240.Terminal69OneZeroSmall
