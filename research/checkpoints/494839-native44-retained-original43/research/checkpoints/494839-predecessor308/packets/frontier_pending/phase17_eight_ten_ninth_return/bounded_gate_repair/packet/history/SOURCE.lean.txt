import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal17EightTenNinthReturn
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (n : Fin 3) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,16,16,8,10,16+n.val] a.val).take 9
def row19 (n : Fin 3) (a b : Fin 2) : List Nat :=
  (step 18 (row18 n a) b.val).take 9
def row20 (n : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 n a b) c.val).take 9
def row21 (n : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 n a b c) d.val).take 8
def row22 (n : Fin 3) (a b c d e : Fin 2) : List Nat :=
  (step 21 (row21 n a b c d) e.val).take 8
def row23 (n : Fin 3) (a b c d e f : Fin 2) : List Nat :=
  (step 22 (row22 n a b c d e) f.val).take 8
def row24 (n : Fin 3) (a b c d e f g : Fin 2) : List Nat :=
  (step 23 (row23 n a b c d e f) g.val).take 8
def row25 (n : Fin 3) (a b c d e f g h : Fin 2) : List Nat :=
  (step 24 (row24 n a b c d e f g) h.val).take 7

def Selection (q21 q25 : List Nat) : Prop :=
  (q21.take 7=[9,5,13,8,14,16,8] ∧
    (q25.take 6=[8,12,10,1,1,5] ∨ q25.take 6=[8,12,10,1,1,6] ∨
     q25.take 6=[8,12,10,1,1,7] ∨ q25.take 6=[8,12,10,1,1,8])) ∨
  (q21.take 7=[9,5,13,8,14,16,9] ∧ q25.take 6=[8,12,10,1,0,0])

def ReturnCover (q25 : List Nat) : Prop :=
  q25=[8,12,10,1,0,0] ∨ q25=[8,12,10,1,1,5] ∨
  q25=[8,12,10,1,1,6] ∨ q25=[8,12,10,1,1,7]

private def Gate (n : Fin 3) (a b c d e f g h : Fin 2) : Prop :=
  ((row24 n a b c d e f g).getD 5 0+
    ((row24 n a b c d e f g).getD 6 0+
      ((row24 n a b c d e f g).getD 7 0+h.val)/10)/10)/10=1 →
  Selection (row21 n a b c d) (row25 n a b c d e f g h)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (n : Fin 3) (a b c d e f g h : Fin 2) :
    Decidable (Gate n a b c d e f g h) := by
  unfold Gate Selection
  infer_instance

private theorem at_zero : ∀ a b c d e f g h : Fin 2, Gate 0 a b c d e f g h := by
  decide +kernel
private theorem at_one : ∀ a b c d e f g h : Fin 2, Gate 1 a b c d e f g h := by
  decide +kernel
private theorem at_two : ∀ a b c d e f g h : Fin 2, Gate 2 a b c d e f g h := by
  decide +kernel

private theorem three_cases : ∀ n : Fin 3, n=0 ∨ n=1 ∨ n=2 := by decide +kernel

theorem first_five : ∀ n : Fin 3, ∀ a b c d : Fin 2,
    (row21 n a b c d).take 5=[9,5,13,8,14] := by decide +kernel

theorem certificate (n : Fin 3) (a b c d e f g h : Fin 2)
    (gate24 : ((row24 n a b c d e f g).getD 5 0+
      ((row24 n a b c d e f g).getD 6 0+
        ((row24 n a b c d e f g).getD 7 0+h.val)/10)/10)/10=1) :
    Selection (row21 n a b c d) (row25 n a b c d e f g h) := by
  rcases three_cases n with rfl | rfl | rfl
  · exact at_zero a b c d e f g h gate24
  · exact at_one a b c d e f g h gate24
  · exact at_two a b c d e f g h gate24

theorem selection_remove_eight (q21 q25 : List Nat) (selected : Selection q21 q25)
    (excluded : q25.take 6≠[8,12,10,1,1,8]) : ReturnCover (q25.take 6) := by
  rcases selected with arm | arm
  · rcases arm.2 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact False.elim (excluded h)
  · exact Or.inl arm.2

#print axioms first_five
#print axioms certificate
#print axioms selection_remove_eight
end W20ScalarT240.Terminal17EightTenNinthReturn
