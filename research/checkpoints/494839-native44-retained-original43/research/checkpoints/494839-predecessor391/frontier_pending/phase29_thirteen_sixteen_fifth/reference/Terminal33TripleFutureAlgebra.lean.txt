import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal33TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (u v : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 33 [10,1+4*u.val+2*v.val,x.val] a.val).take 3
def row35 (u v : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 34 (row34 u v x a) b.val).take 3
def row36 (u v : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 35 (row35 u v x a b) c.val).take 3
def row37 (u v : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 u v x a b c) d.val).take 2

def ThirdCover (u v x : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ x∈[0,1,2,6,7]) ∨
  (u=0 ∧ v=1 ∧ x∈[2,3,4,6,7,9]) ∨
  (u=1 ∧ v=0 ∧ x∈[9,10,11,12,14,16,17]) ∨
  (u=1 ∧ v=1 ∧ x∈[12,13,16,17])

def TailProfile (u v x a c h : Nat) (q35 q36 q37 : List Nat) : Prop :=
  (v=0 ∧ c=1 ∧ h=1 ∧
    ((x=10*u ∧ a=0) ∨ (u=1 ∧ (x=9 ∨ x=14) ∧ a=1)) ∧
    q35=[6,4,3] ∧ q36=[13,8,7] ∧ q37=[12,15]) ∨
  (v=0 ∧ c=0 ∧ h=0 ∧
    ((x=10*u+1 ∧ a=1) ∨ (x=10*u+6 ∧ a=0)) ∧
    q35=[6,4,6] ∧ q36=[13,8,12] ∧ q37=[12,11]) ∨
  (v=0 ∧ c=0 ∧ h=1 ∧
    ((x=10*u+2 ∧ a=1) ∨ (x=10*u+7 ∧ a=0)) ∧
    q35=[6,4,8] ∧ q36=[13,8,16] ∧ q37=[12,15]) ∨
  (v=1 ∧ c=1 ∧ h=0 ∧
    ((x=10*u+2 ∧ a=0) ∨ (x=10*u+6 ∧ a=1)) ∧
    q35=[6,8,11] ∧ q36=[13,17,3] ∧ q37=[12,11]) ∨
  (v=1 ∧ c=1 ∧ h=1 ∧
    ((x=10*u+3 ∧ a=0) ∨ (x=10*u+7 ∧ a=1)) ∧
    q35=[6,8,13] ∧ q36=[13,17,7] ∧ q37=[12,15]) ∨
  (v=1 ∧ c=0 ∧ h=0 ∧ u=0 ∧
    ((x=4 ∧ a=1) ∨ (x=9 ∧ a=0)) ∧
    q35=[6,8,16] ∧ q36=[13,17,12] ∧ q37=[12,11])

def Profile (u v x a c h : Nat) (q34 q35 q36 q37 : List Nat) : Prop :=
  ThirdCover u v x ∧ q34=[1,3+9*u+4*v,x%10+(x+a)%10] ∧
  TailProfile u v x a c h q35 q36 q37

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u v x a c h : Nat) (q34 q35 q36 q37 : List Nat) :
    Decidable (Profile u v x a c h q34 q35 q36 q37) := by
  unfold Profile ThirdCover TailProfile
  infer_instance

def Gate (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2) : Prop :=
  (x.val+a.val)/10=u.val →
  ((row35 u v x a b).getD 2 0+c.val)/10=v.val →
  (row34 u v x a).take 2=[1,3+9*u.val+4*v.val] →
  (row35 u v x a b).take 2=[6,4+4*v.val] →
  (row36 u v x a b c).take 2=[13,8+9*v.val] →
  row37 u v x a b c d=[12,11+4*h.val] →
  Profile u.val v.val x.val a.val c.val h.val
    (row34 u v x a) (row35 u v x a b) (row36 u v x a b c) (row37 u v x a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2) :
    Decidable (Gate u v x a b c d h) := by
  unfold Gate
  infer_instance

private theorem cell00 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 0 0 x a b c d h := by
  decide +kernel
private theorem cell01 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 0 1 x a b c d h := by
  decide +kernel
private theorem cell10 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 1 0 x a b c d h := by
  decide +kernel
private theorem cell11 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 1 1 x a b c d h := by
  decide +kernel

theorem certificate (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2) :
    Gate u v x a b c d h := by
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  have uu : u=0 ∨ u=1 := by omega
  have vv : v=0 ∨ v=1 := by omega
  rcases uu with rfl | rfl <;> rcases vv with rfl | rfl
  · exact cell00 x a b c d h
  · exact cell01 x a b c d h
  · exact cell10 x a b c d h
  · exact cell11 x a b c d h

theorem profile_cover (u v x a c h : Nat) (q34 q35 q36 q37 : List Nat)
    (p : Profile u v x a c h q34 q35 q36 q37) : ThirdCover u v x := p.1

#print axioms certificate
#print axioms profile_cover
end W20ScalarT240.Terminal33TripleFuture
