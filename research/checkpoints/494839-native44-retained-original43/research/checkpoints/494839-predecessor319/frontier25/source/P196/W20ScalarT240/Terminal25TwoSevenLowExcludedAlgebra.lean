import P196.W20ScalarT240.Terminal21EightReturnCarryAlgebra

namespace W20ScalarT240.Terminal25TwoSevenLowExcluded
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def UpSelection (y d : Nat) (q24 : List Nat) : Prop :=
  (y=14 ∨ y=15 ∨ y=16) ∧
  (y=16 → d=1 ∧ q24=[14,3,18,10,9,10,6,9])

private def UpGate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (Terminal21EightReturnCarry.row25 x a b c d).getD 5 0=7 →
  UpSelection ((Terminal21EightReturnCarry.row25 x a b c d).getD 6 0)
    d.val (Terminal21EightReturnCarry.row24 x a b c)

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (UpGate x a b c d) := by
  unfold UpGate UpSelection
  infer_instance

private theorem up_00 : ∀ a b c d : Fin 2, UpGate 0 a b c d := by
  decide +kernel

private theorem up_01 : ∀ a b c d : Fin 2, UpGate 1 a b c d := by
  decide +kernel

private theorem up_02 : ∀ a b c d : Fin 2, UpGate 2 a b c d := by
  decide +kernel

private theorem up_03 : ∀ a b c d : Fin 2, UpGate 3 a b c d := by
  decide +kernel

private theorem up_04 : ∀ a b c d : Fin 2, UpGate 4 a b c d := by
  decide +kernel

private theorem up_05 : ∀ a b c d : Fin 2, UpGate 5 a b c d := by
  decide +kernel

private theorem up_06 : ∀ a b c d : Fin 2, UpGate 6 a b c d := by
  decide +kernel

private theorem up_07 : ∀ a b c d : Fin 2, UpGate 7 a b c d := by
  decide +kernel

private theorem up_08 : ∀ a b c d : Fin 2, UpGate 8 a b c d := by
  decide +kernel

private theorem up_09 : ∀ a b c d : Fin 2, UpGate 9 a b c d := by
  decide +kernel

private theorem up_10 : ∀ a b c d : Fin 2, UpGate 10 a b c d := by
  decide +kernel

private theorem up_11 : ∀ a b c d : Fin 2, UpGate 11 a b c d := by
  decide +kernel

private theorem up_12 : ∀ a b c d : Fin 2, UpGate 12 a b c d := by
  decide +kernel

private theorem up_13 : ∀ a b c d : Fin 2, UpGate 13 a b c d := by
  decide +kernel

private theorem up_14 : ∀ a b c d : Fin 2, UpGate 14 a b c d := by
  decide +kernel

private theorem up_15 : ∀ a b c d : Fin 2, UpGate 15 a b c d := by
  decide +kernel

private theorem up_16 : ∀ a b c d : Fin 2, UpGate 16 a b c d := by
  decide +kernel

private theorem up_17 : ∀ a b c d : Fin 2, UpGate 17 a b c d := by
  decide +kernel

private theorem up_18 : ∀ a b c d : Fin 2, UpGate 18 a b c d := by
  decide +kernel

private theorem values19 : ∀ x : Fin 19, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
  decide +kernel

theorem upstream_selection (x : Fin 19) (a b c d : Fin 2)
    (hsix : (Terminal21EightReturnCarry.row25 x a b c d).getD 5 0=7) :
    UpSelection ((Terminal21EightReturnCarry.row25 x a b c d).getD 6 0)
      d.val (Terminal21EightReturnCarry.row24 x a b c) := by
  rcases values19 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact up_00 a b c d hsix
  · exact up_01 a b c d hsix
  · exact up_02 a b c d hsix
  · exact up_03 a b c d hsix
  · exact up_04 a b c d hsix
  · exact up_05 a b c d hsix
  · exact up_06 a b c d hsix
  · exact up_07 a b c d hsix
  · exact up_08 a b c d hsix
  · exact up_09 a b c d hsix
  · exact up_10 a b c d hsix
  · exact up_11 a b c d hsix
  · exact up_12 a b c d hsix
  · exact up_13 a b c d hsix
  · exact up_14 a b c d hsix
  · exact up_15 a b c d hsix
  · exact up_16 a b c d hsix
  · exact up_17 a b c d hsix
  · exact up_18 a b c d hsix

def row26 (y : Fin 3) (a : Fin 2) : List Nat :=
  (step 25 [8,12,10,1,1,7,14+y.val] a.val).take 7
def row27 (y : Fin 3) (a b : Fin 2) : List Nat :=
  (step 26 (row26 y a) b.val).take 7
def row28 (y : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 27 (row27 y a b) c.val).take 7
def row29 (y : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 28 (row28 y a b c) d.val).take 6
def row30 (y : Fin 3) (a b c d e : Fin 2) : List Nat :=
  (step 29 (row29 y a b c d) e.val).take 6

def DownSelection (y a c e f : Nat) : Prop :=
  y=2 ∧ a=1 ∧ c=1 ∧ e=0 ∧ f=0

private def DownGate (y : Fin 3) (a b c d e f : Fin 2) : Prop :=
  ((row27 y a b).getD 6 0+c.val)/10=1 →
  ((row29 y a b c d).getD 5 0+e.val)/10=0 →
  ((row30 y a b c d e).getD 5 0+f.val)/10=0 →
  DownSelection y.val a.val c.val e.val f.val

private noncomputable instance (y : Fin 3) (a b c d e f : Fin 2) :
    Decidable (DownGate y a b c d e f) := by
  unfold DownGate DownSelection
  infer_instance

private theorem down_00 : ∀ b c d e f : Fin 2, DownGate 0 0 b c d e f := by
  decide +kernel

private theorem down_01 : ∀ b c d e f : Fin 2, DownGate 0 1 b c d e f := by
  decide +kernel

private theorem down_10 : ∀ b c d e f : Fin 2, DownGate 1 0 b c d e f := by
  decide +kernel

private theorem down_11 : ∀ b c d e f : Fin 2, DownGate 1 1 b c d e f := by
  decide +kernel

private theorem down_20 : ∀ b c d e f : Fin 2, DownGate 2 0 b c d e f := by
  decide +kernel

private theorem down_21 : ∀ b c d e f : Fin 2, DownGate 2 1 b c d e f := by
  decide +kernel

private theorem values3 : ∀ y : Fin 3, y=0 ∨ y=1 ∨ y=2 := by
  decide +kernel

private theorem bits2 : ∀ a : Fin 2, a=0 ∨ a=1 := by
  decide +kernel

theorem downstream_selection (y : Fin 3) (a b c d e f : Fin 2)
    (g27 : ((row27 y a b).getD 6 0+c.val)/10=1)
    (g29 : ((row29 y a b c d).getD 5 0+e.val)/10=0)
    (g30 : ((row30 y a b c d e).getD 5 0+f.val)/10=0) :
    DownSelection y.val a.val c.val e.val f.val := by
  rcases values3 y with rfl | rfl | rfl <;>
    rcases bits2 a with rfl | rfl
  · exact down_00 b c d e f g27 g29 g30
  · exact down_01 b c d e f g27 g29 g30
  · exact down_10 b c d e f g27 g29 g30
  · exact down_11 b c d e f g27 g29 g30
  · exact down_20 b c d e f g27 g29 g30
  · exact down_21 b c d e f g27 g29 g30

theorem low_prefix_exit (l : Nat) (hl : l≤1) :
    (norm [14,3,18,10,9,10,6,9] l).2=0 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

def FinalMiddleSelection (z p : Nat) : Prop :=
  (z=0 ∧ p=9) ∨ (z=1 ∧ p=4) ∨ (z=2 ∧ p=8)

theorem final_middle (z c p : Nat)
    (selected : Terminal21EightReturnCarry.ReducedMiddleSelection z c p)
    (blocked : z=2 → c=1 → False) :
    c=0 ∧ FinalMiddleSelection z p := by
  rcases selected with arm | arm | arm | arm
  · exact ⟨arm.2.1,Or.inl ⟨arm.1,arm.2.2⟩⟩
  · exact ⟨arm.2.1,Or.inr (Or.inl ⟨arm.1,arm.2.2⟩)⟩
  · exact ⟨arm.2.1,Or.inr (Or.inr ⟨arm.1,arm.2.2⟩)⟩
  · exact False.elim (blocked arm.1 arm.2.1)

theorem final_seven (z p : Nat)
    (selected : FinalMiddleSelection z p) (hz : z=2) : p=8 := by
  rcases selected with arm | arm | arm <;> omega

theorem seven_high_fifth (z c p : Nat)
    (selected : Terminal21EightReturnCarry.ReducedMiddleSelection z c p)
    (hz : z=2) (hc : c=1) : p=9 := by
  rcases selected with arm | arm | arm | arm <;> omega

#print axioms upstream_selection
#print axioms downstream_selection
#print axioms low_prefix_exit
#print axioms final_middle
#print axioms final_seven
end W20ScalarT240.Terminal25TwoSevenLowExcluded
