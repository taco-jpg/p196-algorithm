import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal45PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row46 (j : Fin 2) (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 45 [4+5*j.val,v.val] a.val).take 2
def row47 (j : Fin 2) (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 46 (row46 j v a) b.val).take 2
def row48 (j : Fin 2) (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 47 (row47 j v a b) c.val).take 2
def row49 (j : Fin 2) (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 48 (row48 j v a b c) d.val).take 1

def Profile (j v a c : Nat) (q46 q47 q48 q49 : List Nat) : Prop :=
  j+a=1 ∧ v=5+2*c ∧ q46=[9,11+4*c] ∧ q47=[13,1+4*c] ∧
  q48=[7,3+9*c] ∧ q49=[10]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j v a c : Nat) (q46 q47 q48 q49 : List Nat) :
    Decidable (Profile j v a c q46 q47 q48 q49) := by unfold Profile; infer_instance

def Gate (j : Fin 2) (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row46 j v a)=9 → headDigit (row47 j v a b)=13 →
  headDigit (row48 j v a b c)=7 → headDigit (row49 j v a b c d)=10 →
  Profile j.val v.val a.val c.val (row46 j v a) (row47 j v a b)
    (row48 j v a b c) (row49 j v a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j : Fin 2) (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate j v a b c d) := by unfold Gate; infer_instance

private theorem cell0 : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate 0 v a b c d := by
  decide +kernel
private theorem cell1 : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate 1 v a b c d := by
  decide +kernel

theorem certificate (j : Fin 2) (v : Fin 19) (a b c d : Fin 2) : Gate j v a b c d := by
  rcases j with ⟨j,hj⟩
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl | rfl
  · exact cell0 v a b c d
  · exact cell1 v a b c d

#print axioms certificate
end W20ScalarT240.Terminal45PairFuture
