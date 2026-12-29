import P196.W20ScalarT240.Terminal29NineFifthAlgebra

namespace W20ScalarT240.Terminal21EightReturnCarry
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row22 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,14,16,8,x.val] a.val).take 8
def row23 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 22 (row22 x a) b.val).take 8
def row24 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 23 (row23 x a b) c.val).take 8
def row25 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 24 (row24 x a b c) d.val).take 7

def FiveSelection (x a c v y : Nat) : Prop :=
  (x+a)/10=0 ∧ (v+c)/10=0 ∧ (v=7 ∨ v=8 ∨ v=9) ∧
  10≤y ∧ y≤14

private def Gate (x : Fin 19) (a b c d : Fin 2) : Prop :=
  (row25 x a b c d).getD 5 0=5 →
  FiveSelection x.val a.val c.val ((row23 x a b).getD 7 0)
    ((row25 x a b c d).getD 6 0)

private noncomputable instance (x : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate x a b c d) := by
  unfold Gate FiveSelection
  infer_instance

private theorem at_00 : ∀ a b c d : Fin 2, Gate 0 a b c d := by
  decide +kernel

private theorem at_01 : ∀ a b c d : Fin 2, Gate 1 a b c d := by
  decide +kernel

private theorem at_02 : ∀ a b c d : Fin 2, Gate 2 a b c d := by
  decide +kernel

private theorem at_03 : ∀ a b c d : Fin 2, Gate 3 a b c d := by
  decide +kernel

private theorem at_04 : ∀ a b c d : Fin 2, Gate 4 a b c d := by
  decide +kernel

private theorem at_05 : ∀ a b c d : Fin 2, Gate 5 a b c d := by
  decide +kernel

private theorem at_06 : ∀ a b c d : Fin 2, Gate 6 a b c d := by
  decide +kernel

private theorem at_07 : ∀ a b c d : Fin 2, Gate 7 a b c d := by
  decide +kernel

private theorem at_08 : ∀ a b c d : Fin 2, Gate 8 a b c d := by
  decide +kernel

private theorem at_09 : ∀ a b c d : Fin 2, Gate 9 a b c d := by
  decide +kernel

private theorem at_10 : ∀ a b c d : Fin 2, Gate 10 a b c d := by
  decide +kernel

private theorem at_11 : ∀ a b c d : Fin 2, Gate 11 a b c d := by
  decide +kernel

private theorem at_12 : ∀ a b c d : Fin 2, Gate 12 a b c d := by
  decide +kernel

private theorem at_13 : ∀ a b c d : Fin 2, Gate 13 a b c d := by
  decide +kernel

private theorem at_14 : ∀ a b c d : Fin 2, Gate 14 a b c d := by
  decide +kernel

private theorem at_15 : ∀ a b c d : Fin 2, Gate 15 a b c d := by
  decide +kernel

private theorem at_16 : ∀ a b c d : Fin 2, Gate 16 a b c d := by
  decide +kernel

private theorem at_17 : ∀ a b c d : Fin 2, Gate 17 a b c d := by
  decide +kernel

private theorem at_18 : ∀ a b c d : Fin 2, Gate 18 a b c d := by
  decide +kernel

private theorem value_cases : ∀ x : Fin 19, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 ∨ x=16 ∨ x=17 ∨ x=18 := by
  decide +kernel

theorem five_selection (x : Fin 19) (a b c d : Fin 2)
    (hsix : (row25 x a b c d).getD 5 0=5) :
    FiveSelection x.val a.val c.val ((row23 x a b).getD 7 0)
      ((row25 x a b c d).getD 6 0) := by
  rcases value_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact at_00 a b c d hsix
  · exact at_01 a b c d hsix
  · exact at_02 a b c d hsix
  · exact at_03 a b c d hsix
  · exact at_04 a b c d hsix
  · exact at_05 a b c d hsix
  · exact at_06 a b c d hsix
  · exact at_07 a b c d hsix
  · exact at_08 a b c d hsix
  · exact at_09 a b c d hsix
  · exact at_10 a b c d hsix
  · exact at_11 a b c d hsix
  · exact at_12 a b c d hsix
  · exact at_13 a b c d hsix
  · exact at_14 a b c d hsix
  · exact at_15 a b c d hsix
  · exact at_16 a b c d hsix
  · exact at_17 a b c d hsix
  · exact at_18 a b c d hsix

def ReducedMiddleSelection (z c p : Nat) : Prop :=
  (z=0 ∧ c=0 ∧ p=9) ∨
  (z=1 ∧ c=0 ∧ p=4) ∨
  (z=2 ∧ c=0 ∧ p=8) ∨
  (z=2 ∧ c=1 ∧ p=9)

theorem remove_zero_inlet (z a c p : Nat)
    (selected : Terminal29NineFifth.MiddleSelection z a c p)
    (five_high : z=0 → a=1) :
    a=1 ∧ ReducedMiddleSelection z c p := by
  rcases selected with arm | arm | arm | arm | arm
  · have high := five_high arm.1
    omega
  · exact ⟨arm.2.1,Or.inl ⟨arm.1,arm.2.2.1,arm.2.2.2⟩⟩
  · exact ⟨arm.2.1,Or.inr (Or.inl ⟨arm.1,arm.2.2.1,arm.2.2.2⟩)⟩
  · exact ⟨arm.2.1,Or.inr (Or.inr (Or.inl ⟨arm.1,arm.2.2.1,arm.2.2.2⟩))⟩
  · exact ⟨arm.2.1,Or.inr (Or.inr (Or.inr ⟨arm.1,arm.2.2.1,arm.2.2.2⟩))⟩

theorem reduced_zero (z c p : Nat)
    (selected : ReducedMiddleSelection z c p) (hz : z=0) : c=0 ∧ p=9 := by
  rcases selected with arm | arm | arm | arm <;> omega

#print axioms five_selection
#print axioms remove_zero_inlet
#print axioms reduced_zero
end W20ScalarT240.Terminal21EightReturnCarry
