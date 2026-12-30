import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal33PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 33 [10,v.val] a.val).take 2
def row35 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 34 (row34 v a) b.val).take 2
def row36 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 35 (row35 v a b) c.val).take 2
def row37 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 v a b c) d.val).take 1

def PairProfile (v a c : Nat) : Prop :=
  (v=1 ∧ a=0 ∧ c=0) ∨ (v=5 ∧ a=1 ∧ c=0) ∨
  (v=3 ∧ a=0 ∧ c=1) ∨ (v=7 ∧ a=1 ∧ c=1)

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  PairProfile v.val a.val c.val ∧
  row34 v a=[1,3+9*a.val+4*c.val] ∧
  row35 v a b=[6,4+4*c.val] ∧
  row36 v a b c=[13,8+9*c.val] ∧ row37 v a b c d=[12]

private instance (v a c : Nat) : Decidable (PairProfile v a c) := by
  unfold PairProfile
  infer_instance
private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row34 v a)=1 →
  headDigit (row36 v a b c)=13 →
  headDigit (row37 v a b c d)=12 → RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

theorem pair_formula (v a c : Nat) (h : PairProfile v a c) :
    v=1+4*a+2*c := by
  rcases h with h | h | h | h <;> omega

#print axioms certificate
#print axioms pair_formula
end W20ScalarT240.Terminal33PairFuture
