import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal41PairFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row42 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 41 [2,v.val] a.val).take 2
def row43 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 42 (row42 v a) b.val).take 2
def row44 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 43 (row43 v a b) c.val).take 2
def row45 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 44 (row44 v a b c) d.val).take 1

def RegularProfile (v a c : Nat) (q42 q43 q44 q45 : List Nat) : Prop :=
  (((v=3 ∧ a=0) ∨ (v=7 ∧ a=1)) ∧ c=0 ∧
    q42=[4,6+9*a] ∧ q43=[11,10] ∧ q44=[3,1] ∧ q45=[4]) ∨
  (((v=4 ∧ a=0) ∨ (v=8 ∧ a=1)) ∧ c=1 ∧
    q42=[4,8+9*a] ∧ q43=[11,12] ∧ q44=[3,6] ∧ q45=[9])

def Profile (v a b c : Nat) (q42 q43 q44 q45 : List Nat) : Prop :=
  RegularProfile v a c q42 q43 q44 q45 ∨
  (v=4 ∧ a=1 ∧ b=1 ∧ c=1 ∧ q42=[4,9] ∧ q43=[11,14] ∧ q44=[3,10] ∧ q45=[4])

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v a b c : Nat) (q42 q43 q44 q45 : List Nat) :
    Decidable (Profile v a b c q42 q43 q44 q45) := by
  unfold Profile RegularProfile
  infer_instance

theorem certificate : ∀ v : Fin 19, ∀ a b c d : Fin 2,
    headDigit (row42 v a)=4 → headDigit (row43 v a b)=11 →
    headDigit (row44 v a b c)=3 → headDigit (row45 v a b c d)∈[4,9] →
    Profile v.val a.val b.val c.val
      (row42 v a) (row43 v a b) (row44 v a b c) (row45 v a b c d) := by
  decide +kernel

private theorem regular_formula_nat (v a c : Nat)
    (p : (((v=3 ∧ a=0) ∨ (v=7 ∧ a=1)) ∧ c=0) ∨
      (((v=4 ∧ a=0) ∨ (v=8 ∧ a=1)) ∧ c=1)) : v=3+4*a+c := by omega

theorem regular_formula (v a c : Nat) (q42 q43 q44 q45 : List Nat)
    (p : RegularProfile v a c q42 q43 q44 q45) : v=3+4*a+c := by
  apply regular_formula_nat v a c
  rcases p with p | p
  · exact Or.inl ⟨p.1,p.2.1⟩
  · exact Or.inr ⟨p.1,p.2.1⟩

#print axioms certificate
#print axioms regular_formula
end W20ScalarT240.Terminal41PairFuture
