import P196.W20ScalarT240.Terminal65TwoAlgebra

namespace W20ScalarT240.Terminal65Third
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (y : Nat) (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,y,z.val] a.val).take 3
def row67 (y : Nat) (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 y z a) b.val).take 3
def row68 (y : Nat) (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 y z a b) c.val).take 3
def row69 (y : Nat) (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 y z a b c) d.val).take 2

/-- Here a,b,c are the distinct actual cut3 inlets at65,66,67.
The final inlet d remains an independent argument of row69. -/
def Selection (y z a b c v : Nat) : Prop :=
  (y=13 ∧ z=1 ∧ a=1 ∧ c=1 ∧ v=10) ∨
  (y=13 ∧ z=2 ∧ a=1 ∧ c=1 ∧ v=14) ∨
  (y=13 ∧ z=4 ∧ a=0 ∧ b=0 ∧ c=0 ∧ v=10) ∨
  (y=13 ∧ z=6 ∧ a=0 ∧ c=1 ∧ v=10) ∨
  (y=13 ∧ z=7 ∧ a=0 ∧ c=1 ∧ v=14) ∨
  (y=13 ∧ z=8 ∧ a=1 ∧ c=0 ∧ v=10) ∨
  (y=13 ∧ z=9 ∧ a=0 ∧ b=0 ∧ c=0 ∧ v=10) ∨
  (y=15 ∧ z=9 ∧ a=1 ∧ c=1 ∧ v=14) ∨
  (y=15 ∧ z=14 ∧ a=0 ∧ b=1 ∧ c=1 ∧ v=14) ∨
  (y=17 ∧ z=11 ∧ a=1 ∧ c=1 ∧ v=10) ∨
  (y=17 ∧ z=12 ∧ a=1 ∧ c=1 ∧ v=14) ∨
  (y=17 ∧ z=16 ∧ a=0 ∧ c=1 ∧ v=10) ∨
  (y=17 ∧ z=17 ∧ a=0 ∧ c=1 ∧ v=14) ∨
  (y=17 ∧ z=18 ∧ a=1 ∧ c=0 ∧ v=10)

def SourceSelection (y A : Nat) : Prop :=
  (y=13 ∧ A=0) ∨ (y=15 ∧ A=1) ∨ (y=17 ∧ A=1)

def ThirdValues (y z : Nat) : Prop :=
  (y=13 ∧ z∈[1,2,4,6,7,8,9]) ∨
  (y=15 ∧ z∈[9,14]) ∨
  (y=17 ∧ z∈[11,12,16,17,18])

set_option synthInstance.maxSize 4096 in
private instance (y z a b c v : Nat) : Decidable (Selection y z a b c v) := by
  unfold Selection
  infer_instance

def Gate (y : Nat) (z : Fin 19) (a b c d : Fin 2) : Prop :=
  Terminal65Two.Selection y ((z.val+a.val)/10) →
  (row66 y z a).getD 0 0=11 →
  (row67 y z a b).getD 0 0=11 →
  (row68 y z a b c).getD 0 0=3 →
  (row69 y z a b c d).getD 0 0=12 →
  Terminal65Two.MiddleSelection ((row67 y z a b).getD 1 0)
    (((row67 y z a b).getD 2 0+c.val)/10)
    (((row68 y z a b c).getD 2 0+d.val)/10) →
  Terminal65Two.LastSelection ((row68 y z a b c).getD 1 0)
    (((row68 y z a b c).getD 2 0+d.val)/10) →
  (row69 y z a b c d).getD 1 0∈[10,14] →
  Selection y z.val a.val b.val c.val ((row69 y z a b c d).getD 1 0)

private noncomputable instance (y : Nat) (z : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate y z a b c d) := by
  unfold Gate
  infer_instance

private theorem case_eleven : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate 11 z a b c d := by
  decide +kernel
private theorem case_thirteen : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate 13 z a b c d := by
  decide +kernel
private theorem case_fifteen : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate 15 z a b c d := by
  decide +kernel
private theorem case_seventeen : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate 17 z a b c d := by
  decide +kernel
private theorem case_eighteen : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    Gate 18 z a b c d := by
  decide +kernel

theorem certificate (y : Nat) (z : Fin 19) (a b c d : Fin 2)
    (hy : y∈[11,13,15,17,18]) : Gate y z a b c d := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact case_eleven z a b c d
  · exact case_thirteen z a b c d
  · exact case_fifteen z a b c d
  · exact case_seventeen z a b c d
  · exact case_eighteen z a b c d

theorem selected_source_cut (y z a b c v : Nat) (h : Selection y z a b c v) :
    SourceSelection y ((z+a)/10) := by
  rcases h with ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ <;>
    simp [SourceSelection]

theorem selected_thirds (y z a b c v : Nat) (h : Selection y z a b c v) :
    ThirdValues y z := by
  rcases h with ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ |
    ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl,rfl,_⟩ <;>
    simp [ThirdValues]

#print axioms certificate
#print axioms selected_source_cut
#print axioms selected_thirds
end W20ScalarT240.Terminal65Third
