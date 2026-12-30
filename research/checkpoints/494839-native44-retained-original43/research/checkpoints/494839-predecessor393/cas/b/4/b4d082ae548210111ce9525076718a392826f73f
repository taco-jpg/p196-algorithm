import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21ThirteenHigh
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,v.val] a.val).take 4
def row23 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 v a) b.val).take 4
def row24 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 v a b) c.val).take 4
def row25 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 v a b c) d.val).take 3

theorem blocked_trace : ∀ v : Fin 19, ∀ a b c d : Fin 2,
    (v.val+a.val)/10=1 →
    ((row23 v a b).getD 3 0+c.val)/10=0 →
    ((row24 v a b c).getD 3 0+d.val)/10=0 →
    ((row25 v a b c d).getD 2 0=10 ∨
     (row25 v a b c d).getD 2 0=11 ∨
     (row25 v a b c d).getD 2 0=14 ∨
     (row25 v a b c d).getD 2 0=15 ∨
     (row25 v a b c d).getD 2 0=16) → False := by
  decide +kernel

theorem step22_seven : ∀ b : Fin 2,
    (step 22 [18,11,7] b.val).take 3=[16,11,9] := by
  decide +kernel

#print axioms blocked_trace
#print axioms step22_seven
end W20ScalarT240.Terminal21ThirteenHigh
