import P196.W20ScalarT240.Terminal37TripleFutureAlgebra

namespace W20ScalarT240.Terminal33SmallExcluded
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row34 (u v : Fin 2) (z x : Fin 19) (a : Fin 2) : List Nat :=
  (step 33 [10,1+4*u.val+2*v.val,z.val,x.val] a.val).take 4
def row35 (u v : Fin 2) (z x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 34 (row34 u v z x a) b.val).take 4
def row36 (u v : Fin 2) (z x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 35 (row35 u v z x a b) c.val).take 4
def row37 (u v : Fin 2) (z x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 36 (row36 u v z x a b c) d.val).take 3

def BadSmall (u v z : Nat) : Prop :=
  v=0 ∧ ((u=0 ∧ z=0) ∨ (u=1 ∧ (z=9 ∨ z=10)))

def Gate (u v : Fin 2) (z x : Fin 19) (a b c d h : Fin 2) : Prop :=
  (z.val+(x.val+a.val)/10)/10=u.val ∧
  ((row35 u v z x a b).getD 2 0+((row35 u v z x a b).getD 3 0+c.val)/10)/10=v.val ∧
  (row34 u v z x a).take 2=[1,3+9*u.val+4*v.val] ∧
  (row35 u v z x a b).take 2=[6,4+4*v.val] ∧
  (row36 u v z x a b c).take 2=[13,8+9*v.val] ∧
  (row37 u v z x a b c d).take 2=[12,11+4*h.val] ∧
  Terminal37TripleFuture.ThirdCover h.val ((row37 u v z x a b c d).getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (u v : Fin 2) (z x : Fin 19) (a b c d h : Fin 2) :
    Decidable (Gate u v z x a b c d h) := by
  unfold Gate Terminal37TripleFuture.ThirdCover
  infer_instance

private theorem cell000 : ∀ x : Fin 19, ∀ a b c d h : Fin 2,
    ¬Gate 0 0 0 x a b c d h := by decide +kernel
private theorem cell109 : ∀ x : Fin 19, ∀ a b c d h : Fin 2,
    ¬Gate 1 0 9 x a b c d h := by decide +kernel
private theorem cell1010 : ∀ x : Fin 19, ∀ a b c d h : Fin 2,
    ¬Gate 1 0 10 x a b c d h := by decide +kernel

theorem bad_excluded (u v : Fin 2) (z x : Fin 19) (a b c d h : Fin 2)
    (bad : BadSmall u.val v.val z.val) : ¬Gate u v z x a b c d h := by
  rcases u with ⟨u,hu⟩
  rcases v with ⟨v,hv⟩
  rcases z with ⟨z,hz⟩
  rcases bad with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩⟩
  · exact cell000 x a b c d h
  · exact cell109 x a b c d h
  · exact cell1010 x a b c d h

#print axioms bad_excluded
end W20ScalarT240.Terminal33SmallExcluded
