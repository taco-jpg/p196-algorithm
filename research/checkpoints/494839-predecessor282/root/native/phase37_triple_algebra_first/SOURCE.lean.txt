import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal37TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row38 (u : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 37 [12,11+4*u.val,x.val] a.val).take 3
def row39 (u : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 38 (row38 u x a) b.val).take 3
def row40 (u : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 39 (row39 u x a b) c.val).take 3
def row41 (u : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 40 (row40 u x a b c) d.val).take 2

def ThirdCover (u x : Nat) : Prop :=
  x=10*u+3 ∨ x=10*u+8 ∨ (u=0 ∧ (x=4 ∨ x=9))

def Profile (u x a b c v w : Nat) (q38 q39 q40 q41 : List Nat) : Prop :=
  w=c ∧ q38=[6,3+9*u,(x+1)%10+(x+a)%10] ∧
  ((v=0 ∧ ((x=10*u+3 ∧ a=1) ∨ (x=10*u+8 ∧ a=0)) ∧
    q39=[10,9,11] ∧ q40=[2,0,3+c] ∧ q41=[2,3+c]) ∨
   (v=1 ∧ u=0 ∧ (x=4 ∨ x=9) ∧ a=0 ∧ b=1 ∧
    q39=[10,9,13] ∧ q40=[2,0,7+c] ∧ q41=[2,7+c]))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u x a b c v w : Nat) (q38 q39 q40 q41 : List Nat) :
    Decidable (Profile u x a b c v w q38 q39 q40 q41) := by
  unfold Profile
  infer_instance

def Gate (u : Fin 2) (x : Fin 19) (a b c d v w : Fin 2) : Prop :=
  (x.val+a.val)/10=u.val →
  ((row39 u x a b).getD 2 0+c.val)/10=1 →
  (row38 u x a).take 2=[6,3+9*u.val] →
  (row39 u x a b).take 2=[10,9] →
  (row40 u x a b c).take 2=[2,0] →
  row41 u x a b c d=[2,3+4*v.val+w.val] →
  Profile u.val x.val a.val b.val c.val v.val w.val
    (row38 u x a) (row39 u x a b) (row40 u x a b c) (row41 u x a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u : Fin 2) (x : Fin 19) (a b c d v w : Fin 2) :
    Decidable (Gate u x a b c d v w) := by unfold Gate; infer_instance

private theorem cell0 : ∀ x : Fin 19, ∀ a b c d v w : Fin 2, Gate 0 x a b c d v w := by
  decide +kernel
private theorem cell1 : ∀ x : Fin 19, ∀ a b c d v w : Fin 2, Gate 1 x a b c d v w := by
  decide +kernel

theorem certificate (u : Fin 2) (x : Fin 19) (a b c d v w : Fin 2) :
    Gate u x a b c d v w := by
  rcases u with ⟨u,hu⟩
  have cases : u=0 ∨ u=1 := by omega
  rcases cases with rfl | rfl
  · exact cell0 x a b c d v w
  · exact cell1 x a b c d v w

theorem profile_cover (u x a b c v w : Nat) (q38 q39 q40 q41 : List Nat)
    (p : Profile u x a b c v w q38 q39 q40 q41) : ThirdCover u x := by
  rcases p.2.2 with low | high
  · rcases low.2.1 with p | p
    · exact Or.inl p.1
    · exact Or.inr (Or.inl p.1)
  · exact Or.inr (Or.inr ⟨high.2.1,high.2.2.1⟩)

theorem profile_high_route (u x a b c v w : Nat) (q38 q39 q40 q41 : List Nat)
    (p : Profile u x a b c v w q38 q39 q40 q41) (hv : v=1) :
    u=0 ∧ b=1 ∧ q38=[6,3,9] ∧ w=c := by
  rcases p.2.2 with low | high
  · exact False.elim (Nat.zero_ne_one (low.1.symm.trans hv))
  · refine ⟨high.2.1,high.2.2.2.2.1,?_,p.1⟩
    rcases high.2.2.1 with x4 | x9
    · simpa only [high.2.1,high.2.2.2.1,x4] using p.2.1
    · simpa only [high.2.1,high.2.2.2.1,x9] using p.2.1

#print axioms certificate
#print axioms profile_cover
#print axioms profile_high_route
end W20ScalarT240.Terminal37TripleFuture
