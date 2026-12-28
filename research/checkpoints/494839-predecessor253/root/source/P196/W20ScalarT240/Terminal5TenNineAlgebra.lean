import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5TenNine
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row6 (a : Fin 2) : List Nat := (step 5 [7,10,9] a.val).take 3
def row7 (a b : Fin 2) : List Nat := (step 6 (row6 a) b.val).take 3
def row8 (a b c : Fin 2) : List Nat := (step 7 (row7 a b) c.val).take 3
def row9 (a b c d : Fin 2) : List Nat := (step 8 (row8 a b c) d.val).take 2

theorem ten_nine_certificate : ∀ a b c d : Fin 2,
    headDigit (row6 a)=15 → headDigit (row9 a b c d)=5 →
    row9 a b c d=[5,13] := by decide

#print axioms ten_nine_certificate
end W20ScalarT240.Terminal5TenNine
