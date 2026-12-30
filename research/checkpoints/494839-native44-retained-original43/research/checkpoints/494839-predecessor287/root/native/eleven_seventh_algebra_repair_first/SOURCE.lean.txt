import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal17ElevenSeventh
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (k : Fin 2) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,8,11,11,8+k.val,z.val] a.val).take 7

def row19 (k : Fin 2) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 k z a) b.val).take 7

def TailCases (u c v y h : Nat) : Prop :=
  (u=10 ∧ c=0 ∧ v=1 ∧ y=6 ∧ h=0) ∨
  (u=10 ∧ c=1 ∧ v=2 ∧ y=7 ∧ h=0) ∨
  (u=11 ∧ c=0 ∧ v=3 ∧ y=8 ∧ h=0) ∨
  (u=14 ∧ c=1 ∧ v=10 ∧ y=6 ∧ h=1) ∨
  (u=15 ∧ c=0 ∧ v=11 ∧ y=7 ∧ h=1) ∨
  (u=15 ∧ c=1 ∧ v=12 ∧ y=8 ∧ h=1)

def SourceCases (k z a u : Nat) : Prop :=
  (k=0 ∧
    ((u=10 ∧ ((z=10 ∧ a=1) ∨ (z=15 ∧ a=0))) ∨
     (u=11 ∧ ((z=11 ∧ a=0) ∨ (z=15 ∧ a=1))) ∨
     (u=14 ∧ ((z=12 ∧ a=1) ∨ (z=17 ∧ a=0))) ∨
     (u=15 ∧ ((z=13 ∧ a=0) ∨ (z=17 ∧ a=1))))) ∨
  (k=1 ∧ (z=0 ∨ z=2) ∧ u=10+2*z+a)

theorem phase19_last (u c : Nat) :
    (step 19 [6,7,14,11,6,12,u] c).getD 6 0=(u+1)%10+(u+c)%10 := by
  rfl

private noncomputable instance (u c v y h : Nat) : Decidable (TailCases u c v y h) := by
  let P0 : Prop := u=10 ∧ c=0 ∧ v=1 ∧ y=6 ∧ h=0
  let P1 : Prop := u=10 ∧ c=1 ∧ v=2 ∧ y=7 ∧ h=0
  let P2 : Prop := u=11 ∧ c=0 ∧ v=3 ∧ y=8 ∧ h=0
  let P3 : Prop := u=14 ∧ c=1 ∧ v=10 ∧ y=6 ∧ h=1
  let P4 : Prop := u=15 ∧ c=0 ∧ v=11 ∧ y=7 ∧ h=1
  let P5 : Prop := u=15 ∧ c=1 ∧ v=12 ∧ y=8 ∧ h=1
  letI : Decidable P0 := by unfold P0; infer_instance
  letI : Decidable P1 := by unfold P1; infer_instance
  letI : Decidable P2 := by unfold P2; infer_instance
  letI : Decidable P3 := by unfold P3; infer_instance
  letI : Decidable P4 := by unfold P4; infer_instance
  letI : Decidable P5 := by unfold P5; infer_instance
  change Decidable (P0 ∨ P1 ∨ P2 ∨ P3 ∨ P4 ∨ P5)
  infer_instance

private def TailGate (u : Fin 19) (c h : Fin 2) (k : Fin 3) : Prop :=
  (u.val+c.val)/10=1 →
  (u.val+1)%10+(u.val+c.val)%10+5=(6+k.val)+9*h.val →
  TailCases u.val c.val ((u.val+1)%10+(u.val+c.val)%10) (6+k.val) h.val

private noncomputable instance (u : Fin 19) (c h : Fin 2) (k : Fin 3) :
    Decidable (TailGate u c h k) := by
  unfold TailGate
  infer_instance

private theorem tail_certificate : ∀ u : Fin 19, ∀ c h : Fin 2, ∀ k : Fin 3,
    TailGate u c h k := by
  decide +kernel

theorem tail_selection (u c v y h : Nat) (hu : u≤18) (hc : c≤1) (hh : h≤1)
    (cut19 : (u+c)/10=1) (eqv : v=(u+1)%10+(u+c)%10)
    (cover : y=6 ∨ y=7 ∨ y=8) (correlation : v+5=y+9*h) :
    TailCases u c v y h := by
  have selected (k : Fin 3) (hy : y=6+k.val) : TailCases u c v y h := by
    have relation : (u+1)%10+(u+c)%10+5=(6+k.val)+9*h := by
      rw [←eqv,←hy]
      exact correlation
    have p := tail_certificate
      ⟨u,Nat.lt_succ_of_le hu⟩ ⟨c,Nat.lt_succ_of_le hc⟩
      ⟨h,Nat.lt_succ_of_le hh⟩ k cut19 relation
    change TailCases u c ((u+1)%10+(u+c)%10) (6+k.val) h at p
    rw [←eqv,←hy] at p
    exact p
  rcases cover with yy | yy | yy
  · exact selected (0 : Fin 3) yy
  · exact selected (1 : Fin 3) yy
  · exact selected (2 : Fin 3) yy

theorem tail_source_cover (u c v y h : Nat) (p : TailCases u c v y h) :
    u=10 ∨ u=11 ∨ u=14 ∨ u=15 := by
  rcases p with p | p | p | p | p | p <;> omega

set_option synthInstance.maxSize 8192 in
private noncomputable instance (k z a u : Nat) : Decidable (SourceCases k z a u) := by
  unfold SourceCases
  infer_instance

def SourceGate (k : Fin 2) (z : Fin 19) (a b : Fin 2) : Prop :=
  (z.val+a.val)/10=1-k.val →
  (row19 k z a b).take 6=[6,7,14,11,6,12] →
  ((row19 k z a b).getD 6 0=10 ∨ (row19 k z a b).getD 6 0=11 ∨
   (row19 k z a b).getD 6 0=14 ∨ (row19 k z a b).getD 6 0=15) →
  SourceCases k.val z.val a.val ((row19 k z a b).getD 6 0)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (k : Fin 2) (z : Fin 19) (a b : Fin 2) :
    Decidable (SourceGate k z a b) := by unfold SourceGate; infer_instance

private theorem source_eight : ∀ z : Fin 19, ∀ a b : Fin 2, SourceGate 0 z a b := by
  decide +kernel

private theorem source_nine : ∀ z : Fin 19, ∀ a b : Fin 2, SourceGate 1 z a b := by
  decide +kernel

theorem source_selection (k : Fin 2) (z : Fin 19) (a b : Fin 2) :
    SourceGate k z a b := by
  rcases k with ⟨k,hk⟩
  have cases : k=0 ∨ k=1 := by omega
  rcases cases with rfl | rfl
  · exact source_eight z a b
  · exact source_nine z a b

theorem source_nine_projection (k z a u : Nat) (p : SourceCases k z a u)
    (hk : k=1) : (z=0 ∨ z=2) ∧ u=10+2*z+a := by
  rcases p with p | p
  · have impossible : (0 : Nat)=1 := p.1.symm.trans hk
    cases impossible
  · exact p.2

#print axioms phase19_last
#print axioms tail_selection
#print axioms tail_source_cover
#print axioms source_selection
#print axioms source_nine_projection
end W20ScalarT240.Terminal17ElevenSeventh
