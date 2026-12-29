import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal25TwoFiveLowExcluded
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row26 (y : Fin 5) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,5,10+y.val] a.val).take 7
def row27 (y : Fin 5) (a b : Fin 2) : List Nat :=
  (step 26 (row26 y a) b.val).take 7
def row28 (y : Fin 5) (a b c : Fin 2) : List Nat :=
  (step 27 (row27 y a b) c.val).take 7
def row29 (y : Fin 5) (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 y a b c) d.val).take 6
def row30 (y : Fin 5) (a b c d e : Fin 2) : List Nat :=
  (step 29 (row29 y a b c d) e.val).take 6

def Selection (y a c e f : Nat) (q30 : List Nat) : Prop :=
  y=1 ∧ a=1 ∧ c=0 ∧ e=0 ∧ f=0 ∧ q30=[15,4,5,9,9,9]

private def Gate (y : Fin 5) (a b c d e f : Fin 2) : Prop :=
  ((row27 y a b).getD 6 0+c.val)/10=0 →
  ((row29 y a b c d).getD 5 0+e.val)/10=0 →
  ((row30 y a b c d e).getD 5 0+f.val)/10=0 →
  Selection y.val a.val c.val e.val f.val (row30 y a b c d e)

private noncomputable instance (y : Fin 5) (a b c d e f : Fin 2) :
    Decidable (Gate y a b c d e f) := by
  unfold Gate Selection
  infer_instance

private theorem at_00 : ∀ b c d e f : Fin 2, Gate 0 0 b c d e f := by
  decide +kernel

private theorem at_01 : ∀ b c d e f : Fin 2, Gate 0 1 b c d e f := by
  decide +kernel

private theorem at_10 : ∀ b c d e f : Fin 2, Gate 1 0 b c d e f := by
  decide +kernel

private theorem at_11 : ∀ b c d e f : Fin 2, Gate 1 1 b c d e f := by
  decide +kernel

private theorem at_20 : ∀ b c d e f : Fin 2, Gate 2 0 b c d e f := by
  decide +kernel

private theorem at_21 : ∀ b c d e f : Fin 2, Gate 2 1 b c d e f := by
  decide +kernel

private theorem at_30 : ∀ b c d e f : Fin 2, Gate 3 0 b c d e f := by
  decide +kernel

private theorem at_31 : ∀ b c d e f : Fin 2, Gate 3 1 b c d e f := by
  decide +kernel

private theorem at_40 : ∀ b c d e f : Fin 2, Gate 4 0 b c d e f := by
  decide +kernel

private theorem at_41 : ∀ b c d e f : Fin 2, Gate 4 1 b c d e f := by
  decide +kernel

private theorem values5 : ∀ y : Fin 5, y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by
  decide +kernel

private theorem bits2 : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

theorem certificate (y : Fin 5) (a b c d e f : Fin 2)
    (g27 : ((row27 y a b).getD 6 0+c.val)/10=0)
    (g29 : ((row29 y a b c d).getD 5 0+e.val)/10=0)
    (g30 : ((row30 y a b c d e).getD 5 0+f.val)/10=0) :
    Selection y.val a.val c.val e.val f.val (row30 y a b c d e) := by
  rcases values5 y with rfl | rfl | rfl | rfl | rfl <;>
    rcases bits2 a with rfl | rfl
  · exact at_00 b c d e f g27 g29 g30
  · exact at_01 b c d e f g27 g29 g30
  · exact at_10 b c d e f g27 g29 g30
  · exact at_11 b c d e f g27 g29 g30
  · exact at_20 b c d e f g27 g29 g30
  · exact at_21 b c d e f g27 g29 g30
  · exact at_30 b c d e f g27 g29 g30
  · exact at_31 b c d e f g27 g29 g30
  · exact at_40 b c d e f g27 g29 g30
  · exact at_41 b c d e f g27 g29 g30

theorem row31_fixed :
    (step 30 [15,4,5,9,9,9] 0).take 6=[8,10,9,14,18,18] := by
  decide +kernel

theorem row32_fixed (g : Fin 2) :
    (step 31 [8,10,9,14,18,18] g.val).take 6=[18,1,0,10,18,17+g.val] := by
  rcases bits2 g with rfl | rfl <;> decide +kernel

theorem row33_fixed (g h : Fin 2) :
    (step 32 [18,1,0,10,18,17+g.val] h.val).take 5=[10,1,1,10,17+g.val] := by
  rcases bits2 g with rfl | rfl <;> rcases bits2 h with rfl | rfl <;> decide +kernel

def FinalSelection (z p : Nat) : Prop :=
  (z=1 ∧ p=4) ∨ (z=2 ∧ p=8)

theorem remove_five (z p : Nat)
    (selected : (z=0 ∧ p=9) ∨ (z=1 ∧ p=4) ∨ (z=2 ∧ p=8))
    (blocked : z=0 → False) : FinalSelection z p := by
  rcases selected with arm | arm | arm
  · exact False.elim (blocked arm.1)
  · exact Or.inl arm
  · exact Or.inr arm

#print axioms certificate
#print axioms row31_fixed
#print axioms row32_fixed
#print axioms row33_fixed
#print axioms remove_five
end W20ScalarT240.Terminal25TwoFiveLowExcluded
