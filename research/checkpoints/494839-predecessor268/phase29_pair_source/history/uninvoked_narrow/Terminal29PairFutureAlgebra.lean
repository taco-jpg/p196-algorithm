import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal29PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row30 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,v.val] a.val).take 2
def row31 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 v a) b.val).take 2
def row32 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 v a b) c.val).take 2
def row33 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 v a b c) d.val).take 1

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  c.val=1 ∧
  row30 v a=[15,13-9*a.val] ∧
  row31 v a b=[8,10] ∧
  row32 v a b c=[18,1] ∧
  row33 v a b c d=[10]

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row30 v a)=15 →
  headDigit (row32 v a b c)=18 →
  headDigit (row33 v a b c d)=10 →
  v.val=16-5*a.val ∧ RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

#print axioms certificate
end W20ScalarT240.Terminal29PairFuture
