import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 25 [8,v.val] a.val).take 2
def row27 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 26 (row26 v a) b.val).take 2
def row28 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 27 (row27 v a b) c.val).take 2
def row29 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 v a b c) d.val).take 1

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  c.val=0 ∧
  row26 v a=[17,14-9*a.val] ∧
  row27 v a b=[14,13] ∧
  row28 v a b c=[9,7] ∧
  row29 v a b c d=[17]

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row26 v a)=17 →
  headDigit (row28 v a b c)=9 →
  headDigit (row29 v a b c d)=17 →
  v.val=17-5*a.val ∧ RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal25PairFuture
