import P196.W20ScalarT240.Terminal76BoundaryAlgebra

/-! Exact new fourth4 continuation. These identities retain each separate
suffix input and use no saved search result. -/
namespace W20ScalarT240.Terminal17LowFourFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,4,v.val] a.val).take 5
def row19 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 v a) b.val).take 5
def row20 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 v a b) c.val).take 5
def row21 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 v a b c) d.val).take 4

theorem two_high_trace : ∀ b c d : Fin 2,
    row18 2 1=[1,15,12,8,5] ∧
    row19 2 1 b=[6,7,9,11,13] ∧
    row20 2 1 b c=[12,15,9,3,7+c.val] ∧
    row21 2 1 b c d=[9,5,13,10+c.val] := by
  decide +kernel

def moving17 (j : Fin 2) (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 16 [17,2,14,1,3+9*j.val,v.val] a.val).take 5

theorem moving_lower : ∀ j : Fin 2, ∀ v : Fin 19, ∀ a : Fin 2,
    2≤(moving17 j v a).getD 4 0 := by
  decide +kernel

theorem moving_two : ∀ j : Fin 2, ∀ v : Fin 19, ∀ a : Fin 2,
    (moving17 j v a).getD 4 0=2 →
    j.val=1 ∧ v.val=9 ∧ a.val=0 := by
  decide +kernel

#print axioms two_high_trace
#print axioms moving_lower
#print axioms moving_two
end W20ScalarT240.Terminal17LowFourFifth
