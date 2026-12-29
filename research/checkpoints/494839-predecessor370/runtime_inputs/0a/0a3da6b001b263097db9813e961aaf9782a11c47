import P196.W20ScalarT240.Terminal57FiveHighFifthAlgebra

namespace W20ScalarT240.Terminal57FiveHighMiddle
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourceProfile (w : Nat) (q : List Nat) : Prop :=
  q.take 4=[15,16,11,8] ∧ 5≤q.getD 4 0 ∧ q.getD 4 0≤16 ∧ (w=13 → 7≤q.getD 4 0)

private noncomputable instance (w : Nat) (q : List Nat) :
    Decidable (SourceProfile w q) := by
  unfold SourceProfile
  infer_instance

private theorem source13 : ∀ x : Fin 19, ∀ a b : Fin 2,
    (x.val+a.val)/10=0 →
    SourceProfile 13 (Terminal57FiveHighFifth.row59 13 x a b) := by
  decide +kernel

private theorem source17 : ∀ x : Fin 19, ∀ a b : Fin 2,
    (x.val+a.val)/10=1 →
    SourceProfile 17 (Terminal57FiveHighFifth.row59 17 x a b) := by
  decide +kernel

theorem source_certificate (w : Nat) (x : Fin 19) (a b : Fin 2)
    (entry : (w=13 ∧ (x.val+a.val)/10=0) ∨
      (w=17 ∧ (x.val+a.val)/10=1)) :
    SourceProfile w (Terminal57FiveHighFifth.row59 w x a b) := by
  rcases entry with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact source13 x a b h
  · exact source17 x a b h

#print axioms source_certificate

def row60 (v : Fin 19) (c : Fin 2) : List Nat :=
  (step 59 [15,16,11,8,v.val] c.val).take 5
def row61 (v : Fin 19) (c d : Fin 2) : List Nat :=
  (step 60 (row60 v c) d.val).take 4

def Target (z r : Nat) : Prop :=
  (z=11 ∧ r∈[10,11,14,15]) ∨ (z=12 ∧ r∈[10,11,14,15,16])

def Selection (v c z r : Nat) : Prop :=
  (v,c,z,r)∈[(5,1,11,10),(6,0,11,11),(7,1,11,14),(8,0,11,15),
    (10,1,12,10),(11,0,12,11),(12,1,12,14),(13,0,12,15),(13,1,12,16),
    (15,0,12,10),(15,1,12,11)]

private def Gate (v : Fin 19) (c d : Fin 2) : Prop :=
  5≤v.val → v.val≤16 → Target ((row61 v c d).getD 2 0) ((row61 v c d).getD 3 0) →
  Selection v.val c.val ((row61 v c d).getD 2 0) ((row61 v c d).getD 3 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v : Fin 19) (c d : Fin 2) : Decidable (Gate v c d) := by
  unfold Gate Target Selection
  infer_instance

private theorem new_cells : ∀ v : Fin 19, ∀ c d : Fin 2, Gate v c d := by
  decide +kernel

theorem certificate (v : Fin 19) (c d : Fin 2) (lower : 5≤v.val) (upper : v.val≤16)
    (target : Target ((row61 v c d).getD 2 0) ((row61 v c d).getD 3 0)) :
    Selection v.val c.val ((row61 v c d).getD 2 0) ((row61 v c d).getD 3 0) :=
  new_cells v c d lower upper target

#print axioms certificate

theorem selected_values (v c z r : Nat) (h : Selection v c z r) :
    v∈[5,6,7,8,10,11,12,13,15] ∧
    (z=11 → v∈[5,6,7,8]) ∧ (z=12 → v∈[10,11,12,13,15]) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    decide

#print axioms selected_values

theorem source13_eleven (v c r : Nat) (h : Selection v c 11 r) (lower : 7≤v) :
    (v=7 ∧ c=1 ∧ r=14) ∨ (v=8 ∧ c=0 ∧ r=15) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨rfl,rfl,hz,rfl⟩
    simp_all

#print axioms source13_eleven
end W20ScalarT240.Terminal57FiveHighMiddle
