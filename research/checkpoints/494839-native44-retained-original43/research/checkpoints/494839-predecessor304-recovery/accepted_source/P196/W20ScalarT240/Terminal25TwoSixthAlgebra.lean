import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25TwoSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (z : Fin 4) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,2,7+z.val] a.val).take 6
def row27 (z : Fin 4) (a b : Fin 2) : List Nat :=
  (step 26 (row26 z a) b.val).take 6
def row28 (z : Fin 4) (a b c : Fin 2) : List Nat :=
  (step 27 (row27 z a b) c.val).take 6
def row29 (z : Fin 4) (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 z a b c) d.val).take 5
def row30 (z : Fin 4) (a b c d e : Fin 2) : List Nat :=
  (step 29 (row29 z a b c d) e.val).take 5
def row31 (z : Fin 4) (a b c d e f : Fin 2) : List Nat :=
  (step 30 (row30 z a b c d e) f.val).take 5

def Selected (z a k : Nat) : Prop :=
  (z=7 ∧ (k=13 ∨ k=14)) ∨
  (z=8 ∧ a=0 ∧ k=14) ∨
  (z=9 ∧ a=1 ∧ k=16)

private noncomputable instance (z a k : Nat) : Decidable (Selected z a k) := by
  unfold Selected
  infer_instance

def Gate (z : Fin 4) (a b c d e f g : Fin 2) : Prop :=
  ((row31 z a b c d e f).getD 3 0+
    ((row31 z a b c d e f).getD 4 0+g.val)/10)/10=1 →
  Selected (7+z.val) a.val ((row29 z a b c d).getD 3 0)

private noncomputable instance (z : Fin 4) (a b c d e f g : Fin 2) :
    Decidable (Gate z a b c d e f g) := by
  unfold Gate
  infer_instance

private theorem cell0 : ∀ a b c d e f g : Fin 2, Gate 0 a b c d e f g := by
  decide +kernel
private theorem cell1 : ∀ a b c d e f g : Fin 2, Gate 1 a b c d e f g := by
  decide +kernel
private theorem cell2 : ∀ a b c d e f g : Fin 2, Gate 2 a b c d e f g := by
  decide +kernel
private theorem cell3 : ∀ a b c d e f g : Fin 2, Gate 3 a b c d e f g := by
  decide +kernel

theorem certificate (z : Fin 4) (a b c d e f g : Fin 2) :
    Gate z a b c d e f g := by
  rcases z with ⟨z,hz⟩
  have zz : z=0 ∨ z=1 ∨ z=2 ∨ z=3 := by omega
  rcases zz with rfl | rfl | rfl | rfl
  · exact cell0 a b c d e f g
  · exact cell1 a b c d e f g
  · exact cell2 a b c d e f g
  · exact cell3 a b c d e f g

theorem ten_rows : ∀ a b c d : Fin 2,
    row26 3 a=[17,5,1,3,5,a.val] ∧
    row27 3 a b=[14,13,6,4,8,5+a.val] ∧
    row28 3 a b c=[9,7,13,8,16,10+2*a.val+c.val] ∧
    row29 3 a b c d=[17,11,12,15,8+2*a.val+c.val] := by
  decide +kernel

theorem selected_sixth (z a k : Nat) (h : Selected z a k) :
    z=7 ∨ (z=8 ∧ a=0) ∨ (z=9 ∧ a=1) := by
  rcases h with h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.1⟩)

theorem selected_fourth (z a k : Nat) (h : Selected z a k) :
    k=13 ∨ k=14 ∨ k=16 := by
  rcases h with h | h | h
  · rcases h.2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl h.2.2)
  · exact Or.inr (Or.inr h.2.2)

#print axioms certificate
#print axioms ten_rows
#print axioms selected_sixth
#print axioms selected_fourth
end W20ScalarT240.Terminal25TwoSixth
