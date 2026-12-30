import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal41TripleFuture
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row42 (u w : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 41 [2,3+4*u.val+w.val,x.val] a.val).take 3
def row43 (u w : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 42 (row42 u w x a) b.val).take 3
def row44 (u w : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 43 (row43 u w x a b) c.val).take 3
def row45 (u w : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 44 (row44 u w x a b c) d.val).take 2

def ThirdCover (u w x : Nat) : Prop :=
  (w=0 ∧ (x=10*u ∨ x=10*u+5 ∨ (u=1 ∧ (x=9 ∨ x=14)))) ∨
  (u=0 ∧ w=1 ∧ (x=1 ∨ x=3 ∨ x=5 ∨ x=7))

def TailProfile (u w x a b c h : Nat) (q43 q44 q45 : List Nat) : Prop :=
  (w=0 ∧ c=0 ∧ h=0 ∧
    ((x=10*u ∧ a=0) ∨ (u=1 ∧ b=1 ∧ a=1 ∧ (x=9 ∨ x=14))) ∧
    q43=[11,10,6] ∧ q44=[3,1,13] ∧ q45=[4,5]) ∨
  (w=0 ∧ c=0 ∧ h=1 ∧ ((x=10*u ∧ a=1) ∨ (x=10*u+5 ∧ a=0)) ∧
    q43=[11,10,7] ∧ q44=[3,1,15] ∧ q45=[4,7]) ∨
  (u=0 ∧ w=1 ∧ h=1 ∧ ((x=1+2*c ∧ a=0) ∨ (x=5+2*c ∧ a=1)) ∧
    q43=[11,12,10+4*c] ∧ q44=[3,6,1+9*c] ∧ q45=[9,7])

def Profile (u w x a b c h : Nat) (q42 q43 q44 q45 : List Nat) : Prop :=
  ThirdCover u w x ∧ q42=[4,6+9*u+2*w,x%10+(x+a)%10] ∧
  TailProfile u w x a b c h q43 q44 q45

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u w x a b c h : Nat) (q42 q43 q44 q45 : List Nat) :
    Decidable (Profile u w x a b c h q42 q43 q44 q45) := by
  unfold Profile ThirdCover TailProfile
  infer_instance

def Gate (u w : Fin 2) (x : Fin 19) (a b c d h : Fin 2) : Prop :=
  (x.val+a.val)/10=u.val → ((row43 u w x a b).getD 2 0+c.val)/10=w.val →
  (row42 u w x a).take 2=[4,6+9*u.val+2*w.val] →
  (row43 u w x a b).take 2=[11,10+2*w.val] →
  (row44 u w x a b c).take 2=[3,1+5*w.val] →
  row45 u w x a b c d=[4+5*w.val,5+2*h.val] →
  Profile u.val w.val x.val a.val b.val c.val h.val
    (row42 u w x a) (row43 u w x a b) (row44 u w x a b c) (row45 u w x a b c d)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u w : Fin 2) (x : Fin 19) (a b c d h : Fin 2) :
    Decidable (Gate u w x a b c d h) := by unfold Gate; infer_instance

private theorem cell00 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 0 0 x a b c d h := by
  decide +kernel
private theorem cell01 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 0 1 x a b c d h := by
  decide +kernel
private theorem cell10 : ∀ x : Fin 19, ∀ a b c d h : Fin 2, Gate 1 0 x a b c d h := by
  decide +kernel

theorem certificate (u w : Fin 2) (x : Fin 19) (a b c d h : Fin 2)
    (hn : ¬(u.val=1 ∧ w.val=1)) : Gate u w x a b c d h := by
  rcases u with ⟨u,hu⟩
  rcases w with ⟨w,hw⟩
  have uu : u=0 ∨ u=1 := by omega
  have ww : w=0 ∨ w=1 := by omega
  rcases uu with rfl | rfl <;> rcases ww with rfl | rfl
  · exact cell00 x a b c d h
  · exact cell01 x a b c d h
  · exact cell10 x a b c d h
  · exact False.elim (hn ⟨rfl,rfl⟩)

theorem profile_late_one (u w x a b c h : Nat) (q42 q43 q44 q45 : List Nat)
    (p : Profile u w x a b c h q42 q43 q44 q45) (hw : w=1) : h=1 := by
  rcases p.2.2 with p | p | p
  · have impossible : (0:Nat)=1 := p.1.symm.trans hw; cases impossible
  · have impossible : (0:Nat)=1 := p.1.symm.trans hw; cases impossible
  · exact p.2.2.1

#print axioms certificate
#print axioms profile_late_one
end W20ScalarT240.Terminal41TripleFuture
