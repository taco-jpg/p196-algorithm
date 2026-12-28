import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal37PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row38 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 37 [12,v.val] a.val).take 2
def row39 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 38 (row38 v a) b.val).take 2
def row40 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 39 (row39 v a b) c.val).take 2
def row41 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 40 (row40 v a b c) d.val).take 1

def PairProfile (v a c : Nat) : Prop :=
  ((v=11 ∧ a=0) ∨ (v=15 ∧ a=1)) ∧ c=1

def RowsProfile (v : Fin 19) (a b c d : Fin 2) : Prop :=
  PairProfile v.val a.val c.val ∧
  row38 v a=[6,3+9*a.val] ∧ row39 v a b=[10,9] ∧
  row40 v a b c=[2,0] ∧ row41 v a b c d=[2]

private instance (v a c : Nat) : Decidable (PairProfile v a c) := by
  unfold PairProfile
  infer_instance
private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (RowsProfile v a b c d) := by
  unfold RowsProfile
  infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row38 v a)=6 →
  headDigit (row39 v a b)=10 →
  headDigit (row40 v a b c)=2 →
  headDigit (row41 v a b c d)=2 → RowsProfile v a b c d

private instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by
  unfold Gate
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by
  decide +kernel

theorem pair_formula (v a c : Nat) (h : PairProfile v a c) :
    v=11+4*a ∧ c=1 := by
  refine ⟨?_,h.2⟩
  rcases h.1 with p | p <;> omega

#print axioms certificate
#print axioms pair_formula
end W20ScalarT240.Terminal37PairFuture
