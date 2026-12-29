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

private theorem bit_cases : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

private theorem at_zero_0000 : ∀ e f g h : Fin 2,
    Gate 0 0 0 0 0 e f g h := by
  decide +kernel
private theorem at_zero_0001 : ∀ e f g h : Fin 2,
    Gate 0 0 0 0 1 e f g h := by
  decide +kernel
private theorem at_zero_0010 : ∀ e f g h : Fin 2,
    Gate 0 0 0 1 0 e f g h := by
  decide +kernel
private theorem at_zero_0011 : ∀ e f g h : Fin 2,
    Gate 0 0 0 1 1 e f g h := by
  decide +kernel
private theorem at_zero_0100 : ∀ e f g h : Fin 2,
    Gate 0 0 1 0 0 e f g h := by
  decide +kernel
private theorem at_zero_0101 : ∀ e f g h : Fin 2,
    Gate 0 0 1 0 1 e f g h := by
  decide +kernel
private theorem at_zero_0110 : ∀ e f g h : Fin 2,
    Gate 0 0 1 1 0 e f g h := by
  decide +kernel
private theorem at_zero_0111 : ∀ e f g h : Fin 2,
    Gate 0 0 1 1 1 e f g h := by
  decide +kernel
private theorem at_zero_1000 : ∀ e f g h : Fin 2,
    Gate 0 1 0 0 0 e f g h := by
  decide +kernel
private theorem at_zero_1001 : ∀ e f g h : Fin 2,
    Gate 0 1 0 0 1 e f g h := by
  decide +kernel
private theorem at_zero_1010 : ∀ e f g h : Fin 2,
    Gate 0 1 0 1 0 e f g h := by
  decide +kernel
private theorem at_zero_1011 : ∀ e f g h : Fin 2,
    Gate 0 1 0 1 1 e f g h := by
  decide +kernel
private theorem at_zero_1100 : ∀ e f g h : Fin 2,
    Gate 0 1 1 0 0 e f g h := by
  decide +kernel
private theorem at_zero_1101 : ∀ e f g h : Fin 2,
    Gate 0 1 1 0 1 e f g h := by
  decide +kernel
private theorem at_zero_1110 : ∀ e f g h : Fin 2,
    Gate 0 1 1 1 0 e f g h := by
  decide +kernel
private theorem at_zero_1111 : ∀ e f g h : Fin 2,
    Gate 0 1 1 1 1 e f g h := by
  decide +kernel

private theorem at_zero : ∀ a b c d e f g h : Fin 2, Gate 0 a b c d e f g h := by
  intro a b c d
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl
  · exact at_zero_0000
  · exact at_zero_0001
  · exact at_zero_0010
  · exact at_zero_0011
  · exact at_zero_0100
  · exact at_zero_0101
  · exact at_zero_0110
  · exact at_zero_0111
  · exact at_zero_1000
  · exact at_zero_1001
  · exact at_zero_1010
  · exact at_zero_1011
  · exact at_zero_1100
  · exact at_zero_1101
  · exact at_zero_1110
  · exact at_zero_1111

private theorem at_one_0000 : ∀ e f g h : Fin 2,
    Gate 1 0 0 0 0 e f g h := by
  decide +kernel
private theorem at_one_0001 : ∀ e f g h : Fin 2,
    Gate 1 0 0 0 1 e f g h := by
  decide +kernel
private theorem at_one_0010 : ∀ e f g h : Fin 2,
    Gate 1 0 0 1 0 e f g h := by
  decide +kernel
private theorem at_one_0011 : ∀ e f g h : Fin 2,
    Gate 1 0 0 1 1 e f g h := by
  decide +kernel
private theorem at_one_0100 : ∀ e f g h : Fin 2,
    Gate 1 0 1 0 0 e f g h := by
  decide +kernel
private theorem at_one_0101 : ∀ e f g h : Fin 2,
    Gate 1 0 1 0 1 e f g h := by
  decide +kernel
private theorem at_one_0110 : ∀ e f g h : Fin 2,
    Gate 1 0 1 1 0 e f g h := by
  decide +kernel
private theorem at_one_0111 : ∀ e f g h : Fin 2,
    Gate 1 0 1 1 1 e f g h := by
  decide +kernel
private theorem at_one_1000 : ∀ e f g h : Fin 2,
    Gate 1 1 0 0 0 e f g h := by
  decide +kernel
private theorem at_one_1001 : ∀ e f g h : Fin 2,
    Gate 1 1 0 0 1 e f g h := by
  decide +kernel
private theorem at_one_1010 : ∀ e f g h : Fin 2,
    Gate 1 1 0 1 0 e f g h := by
  decide +kernel
private theorem at_one_1011 : ∀ e f g h : Fin 2,
    Gate 1 1 0 1 1 e f g h := by
  decide +kernel
private theorem at_one_1100 : ∀ e f g h : Fin 2,
    Gate 1 1 1 0 0 e f g h := by
  decide +kernel
private theorem at_one_1101 : ∀ e f g h : Fin 2,
    Gate 1 1 1 0 1 e f g h := by
  decide +kernel
private theorem at_one_1110 : ∀ e f g h : Fin 2,
    Gate 1 1 1 1 0 e f g h := by
  decide +kernel
private theorem at_one_1111 : ∀ e f g h : Fin 2,
    Gate 1 1 1 1 1 e f g h := by
  decide +kernel

private theorem at_one : ∀ a b c d e f g h : Fin 2, Gate 1 a b c d e f g h := by
  intro a b c d
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl
  · exact at_one_0000
  · exact at_one_0001
  · exact at_one_0010
  · exact at_one_0011
  · exact at_one_0100
  · exact at_one_0101
  · exact at_one_0110
  · exact at_one_0111
  · exact at_one_1000
  · exact at_one_1001
  · exact at_one_1010
  · exact at_one_1011
  · exact at_one_1100
  · exact at_one_1101
  · exact at_one_1110
  · exact at_one_1111

private theorem at_two_0000 : ∀ e f g h : Fin 2,
    Gate 2 0 0 0 0 e f g h := by
  decide +kernel
private theorem at_two_0001 : ∀ e f g h : Fin 2,
    Gate 2 0 0 0 1 e f g h := by
  decide +kernel
private theorem at_two_0010 : ∀ e f g h : Fin 2,
    Gate 2 0 0 1 0 e f g h := by
  decide +kernel
private theorem at_two_0011 : ∀ e f g h : Fin 2,
    Gate 2 0 0 1 1 e f g h := by
  decide +kernel
private theorem at_two_0100 : ∀ e f g h : Fin 2,
    Gate 2 0 1 0 0 e f g h := by
  decide +kernel
private theorem at_two_0101 : ∀ e f g h : Fin 2,
    Gate 2 0 1 0 1 e f g h := by
  decide +kernel
private theorem at_two_0110 : ∀ e f g h : Fin 2,
    Gate 2 0 1 1 0 e f g h := by
  decide +kernel
private theorem at_two_0111 : ∀ e f g h : Fin 2,
    Gate 2 0 1 1 1 e f g h := by
  decide +kernel
private theorem at_two_1000 : ∀ e f g h : Fin 2,
    Gate 2 1 0 0 0 e f g h := by
  decide +kernel
private theorem at_two_1001 : ∀ e f g h : Fin 2,
    Gate 2 1 0 0 1 e f g h := by
  decide +kernel
private theorem at_two_1010 : ∀ e f g h : Fin 2,
    Gate 2 1 0 1 0 e f g h := by
  decide +kernel
private theorem at_two_1011 : ∀ e f g h : Fin 2,
    Gate 2 1 0 1 1 e f g h := by
  decide +kernel
private theorem at_two_1100 : ∀ e f g h : Fin 2,
    Gate 2 1 1 0 0 e f g h := by
  decide +kernel
private theorem at_two_1101 : ∀ e f g h : Fin 2,
    Gate 2 1 1 0 1 e f g h := by
  decide +kernel
private theorem at_two_1110 : ∀ e f g h : Fin 2,
    Gate 2 1 1 1 0 e f g h := by
  decide +kernel
private theorem at_two_1111 : ∀ e f g h : Fin 2,
    Gate 2 1 1 1 1 e f g h := by
  decide +kernel

private theorem at_two : ∀ a b c d e f g h : Fin 2, Gate 2 a b c d e f g h := by
  intro a b c d
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases d with rfl | rfl
  · exact at_two_0000
  · exact at_two_0001
  · exact at_two_0010
  · exact at_two_0011
  · exact at_two_0100
  · exact at_two_0101
  · exact at_two_0110
  · exact at_two_0111
  · exact at_two_1000
  · exact at_two_1001
  · exact at_two_1010
  · exact at_two_1011
  · exact at_two_1100
  · exact at_two_1101
  · exact at_two_1110
  · exact at_two_1111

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
