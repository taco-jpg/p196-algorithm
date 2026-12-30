import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal49TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row50 (u v : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 49 [10,6+2*v.val-5*u.val,x.val] a.val).take 3
def row51 (u v : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 50 (row50 u v x a) b.val).take 3
def row52 (u v : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 51 (row51 u v x a b) c.val).take 3
def row53 (u v : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 52 (row52 u v x a b c) d.val).take 2

def ThirdCover (u v x : Nat) : Prop :=
  (u=0 ∧ v=0 ∧ x∈[0,1,4,5,6]) ∨
  (u=0 ∧ v=1 ∧ x∈[1,2,3,6,7,8,9]) ∨
  (u=1 ∧ v=1 ∧ x∈[9,11,12,13,14,16,17,18])

def TailProfile (u v x a b c h : Nat) (q51 q52 q53 : List Nat) : Prop :=
  (u=0 ∧ v=0 ∧ h=0 ∧ c=1 ∧ ((x=0 ∧ a=1) ∨ (x=5 ∧ a=0)) ∧
    q51=[6,4,5] ∧ q52=[13,8,11] ∧ q53=[12,10]) ∨
  (u=0 ∧ v=0 ∧ h=1 ∧ c=0 ∧ x=4 ∧ a=1 ∧ b=0 ∧
    q51=[6,4,3] ∧ q52=[13,8,6] ∧ q53=[12,14]) ∨
  (u=0 ∧ v=0 ∧ h=1 ∧ c=1 ∧ ((x=1 ∧ a=1) ∨ (x=6 ∧ a=0)) ∧
    q51=[6,4,7] ∧ q52=[13,8,15] ∧ q53=[12,14]) ∨
  (v=1 ∧ h=0 ∧ c=0 ∧ ((x=10*u+1 ∧ a=1) ∨ (x=10*u+6 ∧ a=0)) ∧
    q51=[6,8,11] ∧ q52=[13,17,2] ∧ q53=[12,10]) ∨
  (v=1 ∧ h=0 ∧ c=1 ∧ ((x=10*u+3 ∧ a=1) ∨ (x=10*u+8 ∧ a=0)) ∧
    q51=[6,8,15] ∧ q52=[13,17,11] ∧ q53=[12,10]) ∨
  (v=1 ∧ h=1 ∧ c=0 ∧ ((x=10*u+2 ∧ a=1) ∨ (x=10*u+7 ∧ a=0)) ∧
    q51=[6,8,13] ∧ q52=[13,17,6] ∧ q53=[12,14]) ∨
  (v=1 ∧ h=1 ∧ c=1 ∧
    ((u=0 ∧ x=9 ∧ a=0) ∨ (u=1 ∧ (x=9 ∨ x=14) ∧ a=1 ∧ b=0)) ∧
    q51=[6,8,17] ∧ q52=[13,17,15] ∧ q53=[12,14])

def Profile (u v x a b c h : Nat) (q50 q51 q52 q53 : List Nat) : Prop :=
  ThirdCover u v x ∧ q50=[0,13+4*v-9*u,x%10+(x+a)%10] ∧
  TailProfile u v x a b c h q51 q52 q53

set_option synthInstance.maxSize 8192 in
private noncomputable instance (u v x a b c h : Nat) (q50 q51 q52 q53 : List Nat) :
    Decidable (Profile u v x a b c h q50 q51 q52 q53) := by
  unfold Profile ThirdCover TailProfile
  infer_instance

def Gate (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2) : Prop :=
  (x.val+a.val)/10=u.val →
  ((row51 u v x a b).getD 2 0+c.val)/10=v.val →
  (row50 u v x a).take 2=[0,13+4*v.val-9*u.val] →
  (row51 u v x a b).take 2=[6,4+4*v.val] →
  (row52 u v x a b c).take 2=[13,8+9*v.val] →
  row53 u v x a b c d=[12,10+4*h.val] →
  Profile u.val v.val x.val a.val b.val c.val h.val
    (row50 u v x a) (row51 u v x a b) (row52 u v x a b c) (row53 u v x a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2) :
    Decidable (Gate u v x a b c d h) := by unfold Gate; infer_instance

private theorem cell00 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 0 0 x a b c d h := by
  decide +kernel
private theorem cell01 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 0 1 x a b c d h := by
  decide +kernel
private theorem cell11 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 1 1 x a b c d h := by
  decide +kernel

theorem certificate (u v : Fin 2) (x : Fin 19) (a b c d h : Fin 2)
    (hn : u.val=1 → v.val=1) : Gate u v x a b c d h := by
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  have uu : u=0 ∨ u=1 := by omega
  have vv : v=0 ∨ v=1 := by omega
  rcases uu with rfl | rfl <;> rcases vv with rfl | rfl
  · exact cell00 x a b c d h
  · exact cell01 x a b c d h
  · have impossible : (0:Nat)=1 := hn rfl
    cases impossible
  · exact cell11 x a b c d h

theorem profile_four_ports (a b c h : Nat) (q50 q51 q52 q53 : List Nat)
    (p : Profile 0 0 4 a b c h q50 q51 q52 q53) : a=1 ∧ b=0 ∧ c=0 := by
  have tail := p.2.2
  simp only [TailProfile,Nat.reduceAdd,Nat.reduceMul,Nat.reduceEqDiff,
    false_and,and_false,true_and,false_or,or_false] at tail
  exact ⟨tail.2.2.1,tail.2.2.2.1,tail.2.1⟩

#print axioms certificate
#print axioms profile_four_ports
end W20ScalarT240.Terminal49TripleFuture
