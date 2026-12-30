import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21NineSmall
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seed20 (v : Fin 10) (a : Fin 2) : List Nat :=
  (step 19 [6,7,14,11,6,12,v.val] a.val).take 7
def seed21 (v : Fin 10) (a b : Fin 2) : List Nat :=
  (step 20 (seed20 v a) b.val).take 6

theorem zero19_upper : ∀ v : Fin 10, ∀ a b : Fin 2,
    (v.val+a.val)/10=0 → (seed21 v a b).getD 5 0≤14 := by
  decide +kernel

def next22 (y : Fin 15) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,9,y.val] a.val).take 6
def next23 (y : Fin 15) (a b : Fin 2) : List Nat :=
  (step 22 (next22 y a) b.val).take 6

theorem small_nine_rows : ∀ y : Fin 15, ∀ a b : Fin 2,
    (y.val+a.val)/10=1 → ((next22 y a).getD 5 0+b.val)/10=1 →
    next22 y a=[18,11,6,18,9,9] ∧ next23 y a b=[16,11,8,15,9,0] := by
  decide +kernel

theorem last_step : ∀ c : Fin 2,
    (step 23 [16,11,8,15,9,0] c.val).take 6=[14,3,18,10,9,1+c.val] := by
  decide +kernel

theorem last_zero : ∀ c d : Fin 2, (1+c.val+d.val)/10=0 := by
  decide +kernel

#print axioms zero19_upper
#print axioms small_nine_rows
#print axioms last_step
#print axioms last_zero
end W20ScalarT240.Terminal21NineSmall
