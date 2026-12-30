import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.OuterThird53PortsFinite

namespace W20ScalarT240.Terminal53RemainingReturn
open Terminal76Boundary OuterThird53Ports
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Five original phase53 pairs not covered by accepted return/exclusion modules. -/
def sourcePair (i : Fin 5) : Nat × Nat :=
  [(10,2),(14,10),(14,11),(14,12),(14,14)].getD i.val (0,0)
def row53 (i : Fin 5) : List Nat := [12,(sourcePair i).1,(sourcePair i).2]
def row54 (i : Fin 5) (a : Fin 2) : List Nat := (step 53 (row53 i) a.val).take 3
def row55 (i : Fin 5) (a b : Fin 2) : List Nat := (step 54 (row54 i a) b.val).take 3
def row56 (i : Fin 5) (a b c : Fin 2) : List Nat := (step 55 (row55 i a b) c.val).take 3
def row57 (i : Fin 5) (a b c d : Fin 2) : List Nat :=
  (step 56 (row56 i a b c) d.val).take 2

def Result (i a c : Nat) (q56 : List Nat) : Prop :=
  ((i=0 ∨ i=3) ∧ a=1 ∧ c=1 ∧ q56=[14,12,15]) ∨
  (i=1 ∧ a=1 ∧ c=0 ∧ q56=[14,12,6])

private def Gate (i : Fin 5) (a b c d : Fin 2) : Prop :=
  CarryHistory (sourcePair i).2 a.val c.val d.val →
  row57 i a b c d=[8,9] → Result i.val a.val c.val (row56 i a b c)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (i : Fin 5) (a b c d : Fin 2) :
    Decidable (Gate i a b c d) := by
  unfold Gate CarryHistory Result
  infer_instance

/-- Only the 5*2^4 new implications; no accepted finite classifier is replayed. -/
private theorem finite_gate : ∀ i : Fin 5, ∀ a b c d : Fin 2, Gate i a b c d := by
  decide +kernel

theorem certificate (i : Fin 5) (a b c d : Fin 2)
    (history : CarryHistory (sourcePair i).2 a.val c.val d.val)
    (pair : row57 i a b c d=[8,9]) :
    Result i.val a.val c.val (row56 i a b c) :=
  finite_gate i a b c d history pair

theorem result_prefix (i a c : Nat) (q56 : List Nat) (h : Result i a c q56) :
    q56=[14,12,6] ∨ q56=[14,12,15] := by
  rcases h with h | h
  · exact Or.inr h.2.2.2
  · exact Or.inl h.2.2.2

theorem source_indices (i a c : Nat) (q56 : List Nat) (h : Result i a c q56) :
    i=0 ∨ i=1 ∨ i=3 := by
  rcases h with h | h
  · rcases h.1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h.1)

#print axioms certificate
#print axioms result_prefix
#print axioms source_indices
end W20ScalarT240.Terminal53RemainingReturn
