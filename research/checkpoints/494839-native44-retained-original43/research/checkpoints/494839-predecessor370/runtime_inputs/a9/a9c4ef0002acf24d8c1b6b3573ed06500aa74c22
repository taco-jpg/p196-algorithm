import P196.W20ScalarT240.Terminal56SixSixthAlgebra

namespace W20ScalarT240.Terminal56SixFourHigh59
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,7,10,z.val] a.val).take 6
def row59 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 z a) b.val).take 6

private def TenGate (z : Fin 19) (a b c : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  ((row59 z a b).getD 5 0+c.val)/10=1 →
  ((row59 z a b).getD 5 0=9 ∧ c.val=1) ∨
    ((z.val=4 ∨ z.val=9) ∧ a.val=0 ∧ b.val=1)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c : Fin 2) :
    Decidable (TenGate z a b c) := by unfold TenGate; infer_instance

private theorem ten_checked : ∀ z : Fin 19, ∀ a b c : Fin 2, TenGate z a b c := by
  decide +kernel

theorem ten_certificate (z : Fin 19) (a b c : Fin 2)
    (cut57 : (z.val+a.val)/10=0)
    (cut59 : ((row59 z a b).getD 5 0+c.val)/10=1) :
    ((row59 z a b).getD 5 0=9 ∧ c.val=1) ∨
      ((z.val=4 ∨ z.val=9) ∧ a.val=0 ∧ b.val=1) :=
  ten_checked z a b c cut57 cut59

theorem ten_rows (z a b c : Nat) (q58 q59 q60 q61 : List Nat)
    (p : Terminal57SevenFourthFifth.Profile z a b c q58 q59 q60 q61)
    (hz : z=10) :
    a=0 ∧ q58=[16,18,14,15,0] ∧ q59=[15,16,14,11,6] ∧
      q60=[11,14,10,3,13+c] ∧ q61=[7,6,4,7+c] := by
  rcases p with p | p
  · have zz := p.1
    rcases zz with zz | zz <;> omega
  · exact p.2

theorem profile_four (y k a : Nat) (q57 : List Nat)
    (p : Terminal56SixSixth.Profile y k a q57) (hy : y=4) :
    a=0 ∧ q57=[8,9,7,7,10] := by
  rcases p with p | p | p
  · rcases p.1 with ⟨yy,_⟩ | ⟨yy,_⟩ <;> omega
  · exact p.2
  · rcases p.1 with ⟨yy,_⟩ | ⟨yy,_⟩ <;> omega

private def TailGate (v : Fin 19) (f : Fin 2) : Prop :=
  (v.val+f.val)/10=1 →
  ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=4 →
  v.val=12 ∧ f.val=0

private noncomputable instance (v : Fin 19) (f : Fin 2) :
    Decidable (TailGate v f) := by unfold TailGate; infer_instance

private theorem tail_checked : ∀ v : Fin 19, ∀ f : Fin 2, TailGate v f := by
  decide +kernel

theorem tail_inverse (v : Fin 19) (f : Fin 2)
    (cut55 : (v.val+f.val)/10=1)
    (image : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=4) :
    v.val=12 ∧ f.val=0 :=
  tail_checked v f cut55 image

def row56seven (v : Fin 19) (f : Fin 2) : List Nat :=
  (step 55 [7,6,3,5,7,12,v.val] f.val).take 7
def row57six (v : Fin 19) (f h : Fin 2) : List Nat :=
  (step 56 (row56seven v f) h.val).take 6

private def EdgeGate (v : Fin 19) (f h : Fin 2) : Prop :=
  (v.val+f.val)/10=0 →
  ((row57six v f h).getD 5 0=4 ∨ (row57six v f h).getD 5 0=9) →
  v.val≤6

private noncomputable instance (v : Fin 19) (f h : Fin 2) :
    Decidable (EdgeGate v f h) := by unfold EdgeGate; infer_instance

private theorem edge_checked : ∀ v : Fin 19, ∀ f h : Fin 2, EdgeGate v f h := by
  decide +kernel

theorem two_edge_upper (v : Fin 19) (f h : Fin 2)
    (cut55 : (v.val+f.val)/10=0)
    (choice : (row57six v f h).getD 5 0=4 ∨ (row57six v f h).getD 5 0=9) :
    v.val≤6 :=
  edge_checked v f h cut55 choice

private def ReflectionGate (i : Fin 2) (u : Fin 19) (l h : Fin 2) : Prop :=
  (u.val+(4+9*i.val+l.val)/10)%10+
      (4+9*i.val+(u.val+h.val)/10)%10=12 →
  7≤(u.val+h.val)%10

private noncomputable instance (i : Fin 2) (u : Fin 19) (l h : Fin 2) :
    Decidable (ReflectionGate i u l h) := by unfold ReflectionGate; infer_instance

private theorem reflection_checked : ∀ i : Fin 2, ∀ u : Fin 19,
    ∀ l h : Fin 2, ReflectionGate i u l h := by
  decide +kernel

theorem reflection_lower (i : Fin 2) (u : Fin 19) (l h : Fin 2)
    (image : (u.val+(4+9*i.val+l.val)/10)%10+
      (4+9*i.val+(u.val+h.val)/10)%10=12) :
    7≤(u.val+h.val)%10 :=
  reflection_checked i u l h image

theorem late_seven_one (h : Nat) (p : (7,h)∈[(6,0),(7,1),(8,1)]) : h=1 := by
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at p
  rcases p with p | p | p <;> omega

#print axioms ten_certificate
#print axioms ten_rows
#print axioms profile_four
#print axioms tail_inverse
#print axioms two_edge_upper
#print axioms reflection_lower
#print axioms late_seven_one
end W20ScalarT240.Terminal56SixFourHigh59
