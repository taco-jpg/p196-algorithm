import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal17FifteenEightNine
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def seven18 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,8,11,15,18,y.val] a.val).take 7
def seven19 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (seven18 y a) b.val).take 7
def seven20 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (seven19 y a b) c.val).take 7
def six21 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (seven20 y a b c) d.val).take 6
def six22 (y : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 21 (six21 y a b c d) e.val).take 6

def Gate (y : Fin 19) (a b c d e f : Fin 2) : Prop :=
  (y.val+a.val)/10=1 →
  ((seven19 y a b).getD 6 0+c.val)/10=0 →
  ((six21 y a b c d).getD 5 0+e.val)/10=1 →
  ((six22 y a b c d e).getD 5 0+f.val)/10=1 →
  seven20 y a b c=[12,15,9,3,14,4,9] ∧ d.val=1 ∧ e.val=1

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Fin 19) (a b c d e f : Fin 2) :
    Decidable (Gate y a b c d e f) := by
  unfold Gate
  infer_instance

private theorem cell_0 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_5 : ∀ a b c d e f : Fin 2,
    Gate (5 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_6 : ∀ a b c d e f : Fin 2,
    Gate (6 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_7 : ∀ a b c d e f : Fin 2,
    Gate (7 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_8 : ∀ a b c d e f : Fin 2,
    Gate (8 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_9 : ∀ a b c d e f : Fin 2,
    Gate (9 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_10 : ∀ a b c d e f : Fin 2,
    Gate (10 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_11 : ∀ a b c d e f : Fin 2,
    Gate (11 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_12 : ∀ a b c d e f : Fin 2,
    Gate (12 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_13 : ∀ a b c d e f : Fin 2,
    Gate (13 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_14 : ∀ a b c d e f : Fin 2,
    Gate (14 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_15 : ∀ a b c d e f : Fin 2,
    Gate (15 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_16 : ∀ a b c d e f : Fin 2,
    Gate (16 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_17 : ∀ a b c d e f : Fin 2,
    Gate (17 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_18 : ∀ a b c d e f : Fin 2,
    Gate (18 : Fin 19) a b c d e f := by
  decide +kernel

theorem column_certificate (y : Fin 19) (a b c d e f : Fin 2) :
    Gate y a b c d e f := by
  have values : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by
    have bound := y.isLt
    omega
  rcases values with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  · have yy : y=(0 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_0 a b c d e f
  · have yy : y=(1 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_1 a b c d e f
  · have yy : y=(2 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_2 a b c d e f
  · have yy : y=(3 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_3 a b c d e f
  · have yy : y=(4 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_4 a b c d e f
  · have yy : y=(5 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_5 a b c d e f
  · have yy : y=(6 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_6 a b c d e f
  · have yy : y=(7 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_7 a b c d e f
  · have yy : y=(8 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_8 a b c d e f
  · have yy : y=(9 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_9 a b c d e f
  · have yy : y=(10 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_10 a b c d e f
  · have yy : y=(11 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_11 a b c d e f
  · have yy : y=(12 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_12 a b c d e f
  · have yy : y=(13 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_13 a b c d e f
  · have yy : y=(14 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_14 a b c d e f
  · have yy : y=(15 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_15 a b c d e f
  · have yy : y=(16 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_16 a b c d e f
  · have yy : y=(17 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_17 a b c d e f
  · have yy : y=(18 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_18 a b c d e f

theorem low_twenty (l : Nat) (hl : l≤1) :
    (norm [12,15,9,3,14,4,9] l).2=0 := by
  have values : l=0 ∨ l=1 := by omega
  rcases values with rfl | rfl <;> rfl

#print axioms column_certificate
#print axioms low_twenty
end W20ScalarT240.Terminal17FifteenEightNine
