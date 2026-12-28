import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal49PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (v : Fin 19) (a : Fin 2) : List Nat := (step 49 [10,v.val] a.val).take 2
def row51 (v : Fin 19) (a b : Fin 2) : List Nat := (step 50 (row50 v a) b.val).take 2
def row52 (v : Fin 19) (a b c : Fin 2) : List Nat := (step 51 (row51 v a b) c.val).take 2
def row53 (v : Fin 19) (a b c d : Fin 2) : List Nat := (step 52 (row52 v a b c) d.val).take 1

def Profile (v a c : Nat) (q50 q51 q52 q53 : List Nat) : Prop :=
  ((a=1 ∧ v=1+2*c ∧ q50=[0,4+4*c]) ∨ (a=0 ∧ v=6+2*c ∧ q50=[0,13+4*c])) ∧
  q51=[6,4+4*c] ∧ q52=[13,8+9*c] ∧ q53=[12]

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v a c : Nat) (q50 q51 q52 q53 : List Nat) :
    Decidable (Profile v a c q50 q51 q52 q53) := by unfold Profile; infer_instance

def Gate (v : Fin 19) (a b c d : Fin 2) : Prop :=
  headDigit (row50 v a)=0 → headDigit (row51 v a b)=6 →
  headDigit (row52 v a b c)=13 → headDigit (row53 v a b c d)=12 →
  Profile v.val a.val c.val (row50 v a) (row51 v a b) (row52 v a b c) (row53 v a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate v a b c d) := by unfold Gate; infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2, Gate v a b c d := by decide +kernel

theorem profile_formula (v a c : Nat) (q50 q51 q52 q53 : List Nat)
    (p : Profile v a c q50 q51 q52 q53) : v+5*a=6+2*c := by
  rcases p.1 with ⟨ha,hv,_⟩ | ⟨ha,hv,_⟩ <;> omega

#print axioms certificate
#print axioms profile_formula
end W20ScalarT240.Terminal49PairFuture
