import P196.W20ScalarT240.Terminal61TwoAlgebra
import P196.W20ScalarT240.Terminal65TwoAlgebra

namespace W20ScalarT240.Terminal61Third
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (y : Nat) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,y,z.val] a.val).take 3
def row63 (y : Nat) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 y z a) b.val).take 3
def row64 (y : Nat) (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 y z a b) c.val).take 3
def row65 (y : Nat) (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 y z a b c) d.val).take 2

def Selection (y z a v : Nat) : Prop :=
  (y,z,a,v)∈[(1,9,1,15),
    (1,9,1,17),
    (1,13,1,11),
    (1,14,0,13),
    (1,14,1,15),
    (1,14,1,17),
    (1,18,0,11),
    (1,18,1,13),
    (4,1,0,11),
    (4,1,1,13),
    (4,2,0,15),
    (4,2,1,17),
    (4,2,1,18),
    (4,5,1,11),
    (4,6,0,13),
    (4,6,1,15),
    (4,7,0,17),
    (4,7,0,18),
    (6,3,1,11),
    (6,4,0,13),
    (6,8,0,11),
    (6,8,1,13),
    (6,9,0,15),
    (8,11,0,11),
    (8,11,1,13),
    (8,12,0,15),
    (8,12,1,17),
    (8,12,1,18),
    (8,15,1,11),
    (8,16,0,13),
    (8,16,1,15),
    (8,17,0,17),
    (8,17,0,18)]

def ThirdValues (y z : Nat) : Prop :=
  (y=1 ∧ z∈[9,13,14,18]) ∨ (y=4 ∧ z∈[1,2,5,6,7]) ∨
  (y=6 ∧ z∈[3,4,8,9]) ∨ (y=8 ∧ z∈[11,12,15,16,17])
private instance (y z : Nat) : Decidable (ThirdValues y z) := by
  unfold ThirdValues
  infer_instance

def Gate (y : Nat) (z : Fin 19) (a b c d : Fin 2) : Prop :=
  Terminal61Two.Selection y ((z.val+a.val)/10) →
  (row62 y z a).getD 0 0=15 →
  (row63 y z a b).getD 0 0=7 →
  (row64 y z a b c).getD 0 0=15 →
  (row65 y z a b c d).getD 0 0=5 →
  ((row63 y z a b).getD 2 0+c.val)/10=1 →
  ((row64 y z a b c).getD 2 0+d.val)/10=0 →
  (row65 y z a b c d).getD 1 0∈[11,13,15,17,18] →
  Selection y z.val a.val ((row65 y z a b c d).getD 1 0)
private noncomputable instance (y : Nat) (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate y z a b c d) := by
  unfold Gate Terminal61Two.Selection Selection
  infer_instance

private theorem case_1 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 1 z a b c d := by
  decide +kernel
private theorem case_4 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 4 z a b c d := by
  decide +kernel
private theorem case_6 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 6 z a b c d := by
  decide +kernel
private theorem case_8 : ∀ z : Fin 19, ∀ a b c d : Fin 2, Gate 8 z a b c d := by
  decide +kernel

theorem certificate (y : Nat) (z : Fin 19) (a b c d : Fin 2)
    (hy : y∈[1,4,6,8]) : Gate y z a b c d := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact case_1 z a b c d
  · exact case_4 z a b c d
  · exact case_6 z a b c d
  · exact case_8 z a b c d

theorem selected_thirds (y z a v : Nat) (h : Selection y z a v) :
    ThirdValues y z := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ <;> decide

#print axioms certificate
#print axioms selected_thirds
end W20ScalarT240.Terminal61Third
