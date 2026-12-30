import P196.W20ScalarT240.Terminal33TripleFutureAlgebra

namespace W20ScalarT240.Terminal29Fourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row30 (i : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 29 [17,11,12+i.val,x.val] a.val).take 4
def row31 (i : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 30 (row30 i x a) b.val).take 4
def row32 (i : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 31 (row31 i x a b) c.val).take 4
def row33 (i : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 32 (row32 i x a b c) d.val).take 3

def Bad33 (u v z : Nat) : Prop :=
  u=1 ∧ ((v=0 ∧ z=14) ∨ (v=1 ∧ z=16))

def Profile (i x a d u v z : Nat) (q32 : List Nat) : Prop :=
  u=i ∧ v=(x+a)/10 ∧
  (Bad33 u v z → d=1 ∧ q32=[18,1,4+2*v,9])

private noncomputable instance (i x a d u v z : Nat) (q32 : List Nat) :
    Decidable (Profile i x a d u v z q32) := by
  unfold Profile Bad33
  infer_instance

def Gate (i : Fin 2) (x : Fin 19) (a b c d u v : Fin 2) : Prop :=
  ((row31 i x a b).getD 3 0+c.val)/10=1 →
  (row33 i x a b c d).take 2=[10,1+4*u.val+2*v.val] →
  Terminal33TripleFuture.ThirdCover u.val v.val ((row33 i x a b c d).getD 2 0) →
  Profile i.val x.val a.val d.val u.val v.val
    ((row33 i x a b c d).getD 2 0) (row32 i x a b c)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (i : Fin 2) (x : Fin 19) (a b c d u v : Fin 2) :
    Decidable (Gate i x a b c d u v) := by
  unfold Gate Terminal33TripleFuture.ThirdCover
  infer_instance

private theorem cell0 : ∀ x : Fin 19, ∀ a b c d u v : Fin 2,
    Gate 0 x a b c d u v := by
  decide +kernel
private theorem cell1 : ∀ x : Fin 19, ∀ a b c d u v : Fin 2,
    Gate 1 x a b c d u v := by
  decide +kernel

theorem certificate (i : Fin 2) (x : Fin 19) (a b c d u v : Fin 2) :
    Gate i x a b c d u v := by
  rcases i with ⟨i,hi⟩
  have cases : i=0 ∨ i=1 := by omega
  rcases cases with rfl | rfl
  · exact cell0 x a b c d u v
  · exact cell1 x a b c d u v

private def CutOptions (v x a : Nat) : Prop :=
  (v=0 ∧ ((x=10 ∧ a=0) ∨ ((x=9 ∨ x=14) ∧ a=1))) ∨
  (v=0 ∧ ((x=11 ∧ a=1) ∨ (x=16 ∧ a=0))) ∨
  (v=0 ∧ ((x=12 ∧ a=1) ∨ (x=17 ∧ a=0))) ∨
  (v=1 ∧ ((x=12 ∧ a=0) ∨ (x=16 ∧ a=1))) ∨
  (v=1 ∧ ((x=13 ∧ a=0) ∨ (x=17 ∧ a=1)))

private theorem bad_cut_nat (v x a : Nat)
    (bad : (v=0 ∧ x=14) ∨ (v=1 ∧ x=16))
    (p : CutOptions v x a) : a=1 := by
  unfold CutOptions at p
  omega

theorem tail_bad_cut (u v x a c h : Nat) (q35 q36 q37 : List Nat)
    (p : Terminal33TripleFuture.TailProfile u v x a c h q35 q36 q37)
    (bad : Bad33 u v x) : a=1 := by
  obtain ⟨rfl,bad⟩ := bad
  apply bad_cut_nat v x a bad
  rcases p with p | p | p | p | p | p
  · refine Or.inl ⟨p.1,?_⟩
    rcases p.2.2.2.1 with s | s
    · exact Or.inl s
    · exact Or.inr ⟨s.2.1,s.2.2⟩
  · exact Or.inr (Or.inl ⟨p.1,p.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p.1,p.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p.1,p.2.2.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p.1,p.2.2.2.1⟩)))
  · exact False.elim (Nat.one_ne_zero p.2.2.2.1)

#print axioms certificate
#print axioms tail_bad_cut
end W20ScalarT240.Terminal29Fourth
