import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal21PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,v.val] a.val).take 2
def row23 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 v a) b.val).take 2
def row24 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 v a b) c.val).take 2
def row25 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 v a b c) d.val).take 1

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  row22 v a=[18,2+9*a.val+4*c.val] ∧
  row23 v a b=[16,11+4*c.val] ∧
  row24 v a b c=[14,3+9*c.val] ∧
  row25 v a b c d=[8]

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row22 v a)=18 →
  headDigit (row24 v a b c)=14 →
  headDigit (row25 v a b c d)=8 →
  v.val=1+4*a.val+2*c.val ∧ RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal21PairFuture
