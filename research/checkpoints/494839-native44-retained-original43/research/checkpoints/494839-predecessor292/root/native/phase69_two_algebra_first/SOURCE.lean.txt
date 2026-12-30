import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal69Two
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The physical exterior ports used by the four original edges. -/
theorem physical_ports :
    leftLow 69 (cut 69)=0 ∧ leftLow 70 (cut 70)=1 ∧
    leftLow 71 (cut 71)=1 ∧ leftLow 72 (cut 72)=1 ∧
    leftHighDigit 70 (cut 70+19)=7 ∧
    leftHighDigit 72 (cut 72+19)=9 := by
  decide +kernel

def row70 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 69 [12,y.val] a.val).take 2
def row71 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 70 (row70 y a) b.val).take 2
def row72 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 y a b) c.val).take 2
def row73 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 y a b c) d.val).take 1

/-- The source coefficient, its own cut2, and the next coefficient stay
correlated. The other suffix inlets are separate arguments of the rows. -/
def Selection (y a z : Nat) : Prop :=
  (y=10 ∧ a=0 ∧ z=1) ∨ (y=14 ∧ a=1 ∧ z=10)

private instance (y a z : Nat) : Decidable (Selection y a z) := by
  unfold Selection
  infer_instance

def Gate (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (row70 y a).getD 0 0=5 →
  (row71 y a b).getD 0 0=13 →
  (row72 y a b c).getD 0 0=7 →
  (row73 y a b c d).getD 0 0=11 →
  Selection y.val a.val ((row70 y a).getD 1 0) ∧
  c.val=0 ∧ row71 y a b=[13,6] ∧
  row72 y a b c=[7,13] ∧ row73 y a b c d=[11]

private noncomputable instance (y : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate y a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate y a b c d := by
  decide +kernel

theorem certificate (y : Fin 19) (a b c d : Fin 2) : Gate y a b c d :=
  checked y a b c d

theorem selected_values (y a z : Nat) (h : Selection y a z) :
    y∈[10,14] ∧ z∈[1,10] := by
  rcases h with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩ <;> decide

#print axioms physical_ports
#print axioms certificate
#print axioms selected_values
end W20ScalarT240.Terminal69Two
