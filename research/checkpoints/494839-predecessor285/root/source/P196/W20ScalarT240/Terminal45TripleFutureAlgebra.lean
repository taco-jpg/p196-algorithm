import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal45TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row46 (j r : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 45 [4+5*j.val,5+2*r.val,x.val] a.val).take 3
def row47 (j r : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 46 (row46 j r x a) b.val).take 3
def row48 (j r : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 47 (row47 j r x a b) c.val).take 3
def row49 (j r : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 48 (row48 j r x a b c) d.val).take 2

def ThirdCover (j r x : Nat) : Prop :=
  (j=0 ∧ r=0 ∧ x∈[9,10,12,14,16,17]) ∨
  (r=1 ∧ x+10*j∈[11,12,13,14,16,17,18])

def TailProfile (j r x a b c p h : Nat) (q47 q48 q49 : List Nat) : Prop :=
  (j=0 ∧ r=0 ∧ p=0 ∧ c=1 ∧ h=0 ∧ b=0 ∧ a=1 ∧ (x=9 ∨ x=14) ∧
    q47=[13,1,1] ∧ q48=[7,3,3] ∧ q49=[10,6]) ∨
  (j=0 ∧ r=0 ∧ p=0 ∧ c=0 ∧ h=0 ∧ ((x=12 ∧ a=0) ∨ (x=16 ∧ a=1)) ∧
    q47=[13,1,6] ∧ q48=[7,3,12] ∧ q49=[10,6]) ∨
  (j=0 ∧ r=0 ∧ p=0 ∧ c=1 ∧ h=1 ∧
    (((x=9 ∨ x=14) ∧ a=1 ∧ b=1) ∨ (x=10 ∧ a=0)) ∧
    q47=[13,1,2] ∧ q48=[7,3,5] ∧ q49=[10,8]) ∨
  (j=0 ∧ r=0 ∧ p=0 ∧ c=0 ∧ h=1 ∧ ((x=12 ∧ a=1) ∨ (x=17 ∧ a=0)) ∧
    q47=[13,1,7] ∧ q48=[7,3,14] ∧ q49=[10,8]) ∨
  (r=1 ∧ p=0 ∧ c=1 ∧ h=0 ∧
    ((x+10*j=12 ∧ a=1) ∨ (x+10*j=17 ∧ a=0)) ∧
    q47=[13,5,11] ∧ q48=[7,12,3] ∧ q49=[10,6]) ∨
  (r=1 ∧ p=0 ∧ c=1 ∧ h=1 ∧
    ((x+10*j=13 ∧ a=0) ∨ (x+10*j=17 ∧ a=1)) ∧
    q47=[13,5,12] ∧ q48=[7,12,5] ∧ q49=[10,8]) ∨
  (r=1 ∧ p=1 ∧ c=1 ∧ h=1 ∧
    ((x+10*j=11 ∧ a=1) ∨ (x+10*j=16 ∧ a=0)) ∧
    q47=[13,5,9] ∧ q48=[7,12,9] ∧ q49=[10,3]) ∨
  (r=1 ∧ p=1 ∧ c=0 ∧ h=1 ∧
    ((x+10*j=12 ∧ a=0) ∨ (x+10*j=16 ∧ a=1)) ∧
    q47=[13,5,10] ∧ q48=[7,12,0] ∧ q49=[10,3]) ∨
  (r=1 ∧ p=1 ∧ c=1 ∧ h=1 ∧
    ((x+10*j=14 ∧ a=0) ∨ (x+10*j=18 ∧ a=1)) ∧
    q47=[13,5,14] ∧ q48=[7,12,9] ∧ q49=[10,3])

def Profile (j r x a b c p h : Nat) (q46 q47 q48 q49 : List Nat) : Prop :=
  ThirdCover j r x ∧ q46=[9,11+4*r,x%10+(x+a)%10] ∧
  TailProfile j r x a b c p h q47 q48 q49

set_option synthInstance.maxSize 8192 in
private noncomputable instance (j r x a b c p h : Nat) (q46 q47 q48 q49 : List Nat) :
    Decidable (Profile j r x a b c p h q46 q47 q48 q49) := by
  unfold Profile ThirdCover TailProfile
  infer_instance

def Gate (j r : Fin 2) (x : Fin 19) (a b c d p h : Fin 2) : Prop :=
  (x.val+a.val)/10+j.val=1 →
  ((row47 j r x a b).getD 2 0+c.val)/10=r.val →
  (row46 j r x a).take 2=[9,11+4*r.val] →
  (row47 j r x a b).take 2=[13,1+4*r.val] →
  (row48 j r x a b c).take 2=[7,3+9*r.val] →
  headDigit (row49 j r x a b c d)=10 →
  (row49 j r x a b c d).getD 1 0+5*p.val=6+2*h.val →
  Profile j.val r.val x.val a.val b.val c.val p.val h.val
    (row46 j r x a) (row47 j r x a b) (row48 j r x a b c) (row49 j r x a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (j r : Fin 2) (x : Fin 19) (a b c d p h : Fin 2) :
    Decidable (Gate j r x a b c d p h) := by unfold Gate; infer_instance

private theorem cell00 : ∀ x : Fin 19, ∀ a b c d p h : Fin 2, Gate 0 0 x a b c d p h := by
  decide +kernel
private theorem cell01 : ∀ x : Fin 19, ∀ a b c d p h : Fin 2, Gate 0 1 x a b c d p h := by
  decide +kernel
private theorem cell11 : ∀ x : Fin 19, ∀ a b c d p h : Fin 2, Gate 1 1 x a b c d p h := by
  decide +kernel

theorem certificate (j r : Fin 2) (x : Fin 19) (a b c d p h : Fin 2)
    (hn : j.val=1 → r.val=1) : Gate j r x a b c d p h := by
  rcases j with ⟨j,hj⟩
  rcases r with ⟨r,hr⟩
  have jj : j=0 ∨ j=1 := by omega
  have rr : r=0 ∨ r=1 := by omega
  rcases jj with rfl | rfl <;> rcases rr with rfl | rfl
  · exact cell00 x a b c d p h
  · exact cell01 x a b c d p h
  · have impossible : (0:Nat)=1 := hn rfl
    cases impossible
  · exact cell11 x a b c d p h

theorem profile_carry_one (j r x a b c p h : Nat) (q46 q47 q48 q49 : List Nat)
    (v : Profile j r x a b c p h q46 q47 q48 q49) (hp : p=1) : r=1 ∧ h=1 := by
  rcases v.2.2 with v | v | v | v | v | v | v | v | v
  · have impossible : (0:Nat)=1 := v.2.2.1.symm.trans hp; cases impossible
  · have impossible : (0:Nat)=1 := v.2.2.1.symm.trans hp; cases impossible
  · have impossible : (0:Nat)=1 := v.2.2.1.symm.trans hp; cases impossible
  · have impossible : (0:Nat)=1 := v.2.2.1.symm.trans hp; cases impossible
  · have impossible : (0:Nat)=1 := v.2.1.symm.trans hp; cases impossible
  · have impossible : (0:Nat)=1 := v.2.1.symm.trans hp; cases impossible
  · exact ⟨v.1,v.2.2.2.1⟩
  · exact ⟨v.1,v.2.2.2.1⟩
  · exact ⟨v.1,v.2.2.2.1⟩

#print axioms certificate
#print axioms profile_carry_one
end W20ScalarT240.Terminal45TripleFuture
