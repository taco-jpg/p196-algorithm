import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65Two
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Literal exterior ports of the four original edges. -/
theorem physical_ports :
    leftLow 65 (cut 65)=0 ∧ leftLow 66 (cut 66)=1 ∧
    leftLow 67 (cut 67)=1 ∧ leftLow 68 (cut 68)=1 ∧
    leftHighDigit 66 (cut 66+19)=9 ∧
    leftHighDigit 68 (cut 68+19)=4 := by
  decide +kernel

def row66 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 65 [5,y.val] a.val).take 2
def row67 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 66 (row66 y a) b.val).take 2
def row68 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 y a b) c.val).take 2
def row69 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 y a b c) d.val).take 1

def Selection (y a : Nat) : Prop :=
  (y=11 ∧ a=0) ∨ (y=13 ∧ a=0) ∨ (y=13 ∧ a=1) ∨
  (y=15 ∧ a=1) ∨ (y=17 ∧ a=1) ∨ (y=18 ∧ a=0)

def MiddleSelection (w c d : Nat) : Prop :=
  (w=4 ∧ c=0 ∧ d=0) ∨ (w=8 ∧ c=1) ∨ (w=9 ∧ c=0 ∧ d=0)

def LastSelection (v d : Nat) : Prop :=
  (v=9 ∧ d=0) ∨ v=18

private instance (y a : Nat) : Decidable (Selection y a) := by
  unfold Selection
  infer_instance
private instance (w c d : Nat) : Decidable (MiddleSelection w c d) := by
  unfold MiddleSelection
  infer_instance
private instance (v d : Nat) : Decidable (LastSelection v d) := by
  unfold LastSelection
  infer_instance

def Gate (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (row66 y a).getD 0 0=11 →
  (row67 y a b).getD 0 0=11 →
  (row68 y a b c).getD 0 0=3 →
  (row69 y a b c d).getD 0 0=12 →
  Selection y.val a.val ∧
  MiddleSelection ((row67 y a b).getD 1 0) c.val d.val ∧
  LastSelection ((row68 y a b c).getD 1 0) d.val ∧
  row69 y a b c d=[12]

private noncomputable instance (y : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate y a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate y a b c d := by
  decide +kernel

theorem certificate (y : Fin 19) (a b c d : Fin 2) : Gate y a b c d :=
  checked y a b c d

theorem selected_values (y a : Nat) (h : Selection y a) :
    y∈[11,13,15,17,18] := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ |
    ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

theorem middle_values (w c d : Nat) (h : MiddleSelection w c d) :
    w∈[4,8,9] := by
  rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_,_⟩ <;> decide

theorem last_values (v d : Nat) (h : LastSelection v d) :
    v∈[9,18] := by
  rcases h with ⟨rfl,_⟩ | rfl <;> decide

#print axioms physical_ports
#print axioms certificate
#print axioms selected_values
#print axioms middle_values
#print axioms last_values
end W20ScalarT240.Terminal65Two
