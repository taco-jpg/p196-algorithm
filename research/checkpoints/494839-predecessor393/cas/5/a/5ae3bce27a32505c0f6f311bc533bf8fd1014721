import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61Two
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,y.val] a.val).take 2
def row63 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 y a) b.val).take 2
def row64 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 y a b) c.val).take 2
def row65 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 y a b c) d.val).take 1

def Selection (y a : Nat) : Prop :=
  (y=1 ∧ a=1) ∨ (y=4 ∧ a=0) ∨ (y=6 ∧ a=0) ∨ (y=8 ∧ a=1)

private instance (y a : Nat) : Decidable (Selection y a) := by
  unfold Selection
  infer_instance

def Gate (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (row62 y a).getD 0 0=15 →
  (row63 y a b).getD 0 0=7 →
  (row64 y a b c).getD 0 0=15 →
  (row65 y a b c d).getD 0 0=5 →
  Selection y.val a.val ∧ c.val=1 ∧ d.val=0 ∧
  row64 y a b c=[15,9] ∧ (row63 y a b).getD 1 0∈[9,14]

private noncomputable instance (y : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate y a b c d) := by
  unfold Gate
  infer_instance

private theorem checked : ∀ y : Fin 19, ∀ a b c d : Fin 2,
    Gate y a b c d := by
  decide +kernel

theorem certificate (y : Fin 19) (a b c d : Fin 2) : Gate y a b c d :=
  checked y a b c d

theorem selected_values (y a : Nat) (h : Selection y a) : y∈[1,4,6,8] := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide

#print axioms certificate
#print axioms selected_values
end W20ScalarT240.Terminal61Two
