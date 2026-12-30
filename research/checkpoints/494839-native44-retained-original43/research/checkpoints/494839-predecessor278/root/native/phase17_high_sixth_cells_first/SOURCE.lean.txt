import P196.W20ScalarT240.Terminal21ThirteenLowFourthAlgebra
namespace W20ScalarT240.Terminal17HighSixth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def sourceFifth (j : Fin 5) : Nat := ([10,11,14,15,16] : List Nat).getD j.val 0
def row18 (j : Fin 5) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,8,11,sourceFifth j,x.val] a.val).take 6
def row19 (j : Fin 5) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 j x a) b.val).take 6
def row20 (j : Fin 5) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 j x a b) c.val).take 6
def row21 (j : Fin 5) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 j x a b c) d.val).take 5
def row22 (j : Fin 5) (x : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 21 (row21 j x a b c d) e.val).take 5

def SixthCover (v x a : Nat) : Prop :=
  (v=10 ∧ (x,a) ∈ ([(3,1),(4,0),(8,0),(8,1),(9,0),(13,0),(13,1),(14,0),(17,1),(18,0),(18,1)] : List (Nat × Nat))) ∨
  (v=11 ∧ (x,a) ∈ ([(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(4,0),(4,1),(5,0),(5,1),(6,0),(6,1),(7,0),(8,1),(9,0),(10,1),(15,0)] : List (Nat × Nat))) ∨
  (v=14 ∧ (x,a) ∈ ([(13,1),(18,0),(18,1)] : List (Nat × Nat))) ∨
  (v=15 ∧ (x,a) ∈ ([(3,0),(3,1),(7,1),(8,0),(8,1),(9,1),(10,0),(10,1),(11,0),(11,1),(12,0),(12,1),(14,0),(14,1),(15,0),(15,1),(16,0),(16,1),(17,0),(18,1)] : List (Nat × Nat))) ∨
  (v=16 ∧ (x,a) ∈ ([(0,1),(5,0)] : List (Nat × Nat)))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (v x a : Nat) : Decidable (SixthCover v x a) := by
  unfold SixthCover
  infer_instance

def Gate (j : Fin 5) (x : Fin 19) (a b c d e f : Fin 2) : Prop :=
  (sourceFifth j+(x.val+a.val)/10)/10=1 →
  ((row19 j x a b).getD 4 0+((row19 j x a b).getD 5 0+c.val)/10)/10=0 →
  (row21 j x a b c d).take 3=[9,5,13] →
  Terminal21ThirteenLowFourth.FourthCover
    ((row21 j x a b c d).getD 3 0) (((row21 j x a b c d).getD 4 0+e.val)/10) →
  (((row21 j x a b c d).getD 3 0=4 ∨ (row21 j x a b c d).getD 3 0=9) →
    ((row22 j x a b c d e).getD 4 0+f.val)/10=0) →
  SixthCover (sourceFifth j) x.val a.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j : Fin 5) (x : Fin 19) (a b c d e f : Fin 2) :
    Decidable (Gate j x a b c d e f) := by
  unfold Gate Terminal21ThirteenLowFourth.FourthCover
  infer_instance

private theorem cell_0_0 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (0 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_1 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (1 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_2 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (2 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_3 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (3 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_4 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (4 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_5 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (5 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_6 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (6 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_7 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (7 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_8 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (8 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_9 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (9 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_10 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (10 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_11 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (11 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_12 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (12 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_13 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (13 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_14 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (14 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_15 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (15 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_16 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (16 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_17 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (17 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_0_18 : ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) (18 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_0 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (0 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_1 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (1 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_2 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (2 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_3 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (3 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_4 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (4 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_5 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (5 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_6 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (6 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_7 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (7 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_8 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (8 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_9 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (9 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_10 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (10 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_11 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (11 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_12 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (12 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_13 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (13 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_14 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (14 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_15 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (15 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_16 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (16 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_17 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (17 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_1_18 : ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) (18 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_0 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (0 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_1 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (1 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_2 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (2 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_3 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (3 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_4 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (4 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_5 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (5 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_6 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (6 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_7 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (7 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_8 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (8 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_9 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (9 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_10 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (10 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_11 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (11 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_12 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (12 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_13 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (13 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_14 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (14 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_15 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (15 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_16 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (16 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_17 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (17 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_2_18 : ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) (18 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_0 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (0 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_1 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (1 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_2 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (2 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_3 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (3 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_4 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (4 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_5 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (5 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_6 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (6 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_7 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (7 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_8 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (8 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_9 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (9 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_10 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (10 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_11 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (11 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_12 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (12 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_13 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (13 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_14 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (14 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_15 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (15 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_16 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (16 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_17 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (17 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_3_18 : ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) (18 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_0 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (0 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_1 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (1 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_2 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (2 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_3 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (3 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_4 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (4 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_5 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (5 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_6 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (6 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_7 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (7 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_8 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (8 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_9 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (9 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_10 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (10 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_11 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (11 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_12 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (12 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_13 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (13 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_14 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (14 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_15 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (15 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_16 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (16 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_17 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (17 : Fin 19) a b c d e f := by
  decide +kernel

private theorem cell_4_18 : ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) (18 : Fin 19) a b c d e f := by
  decide +kernel

private theorem block_0 : ∀ x : Fin 19, ∀ a b c d e f : Fin 2,
    Gate (0 : Fin 5) x a b c d e f := by
  intro x
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have h := x.isLt
    omega
  rcases values with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : x=(0 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_0
  · have eq : x=(1 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_1
  · have eq : x=(2 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_2
  · have eq : x=(3 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_3
  · have eq : x=(4 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_4
  · have eq : x=(5 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_5
  · have eq : x=(6 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_6
  · have eq : x=(7 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_7
  · have eq : x=(8 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_8
  · have eq : x=(9 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_9
  · have eq : x=(10 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_10
  · have eq : x=(11 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_11
  · have eq : x=(12 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_12
  · have eq : x=(13 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_13
  · have eq : x=(14 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_14
  · have eq : x=(15 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_15
  · have eq : x=(16 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_16
  · have eq : x=(17 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_17
  · have eq : x=(18 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_0_18

private theorem block_1 : ∀ x : Fin 19, ∀ a b c d e f : Fin 2,
    Gate (1 : Fin 5) x a b c d e f := by
  intro x
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have h := x.isLt
    omega
  rcases values with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : x=(0 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_0
  · have eq : x=(1 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_1
  · have eq : x=(2 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_2
  · have eq : x=(3 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_3
  · have eq : x=(4 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_4
  · have eq : x=(5 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_5
  · have eq : x=(6 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_6
  · have eq : x=(7 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_7
  · have eq : x=(8 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_8
  · have eq : x=(9 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_9
  · have eq : x=(10 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_10
  · have eq : x=(11 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_11
  · have eq : x=(12 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_12
  · have eq : x=(13 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_13
  · have eq : x=(14 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_14
  · have eq : x=(15 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_15
  · have eq : x=(16 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_16
  · have eq : x=(17 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_17
  · have eq : x=(18 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_1_18

private theorem block_2 : ∀ x : Fin 19, ∀ a b c d e f : Fin 2,
    Gate (2 : Fin 5) x a b c d e f := by
  intro x
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have h := x.isLt
    omega
  rcases values with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : x=(0 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_0
  · have eq : x=(1 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_1
  · have eq : x=(2 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_2
  · have eq : x=(3 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_3
  · have eq : x=(4 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_4
  · have eq : x=(5 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_5
  · have eq : x=(6 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_6
  · have eq : x=(7 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_7
  · have eq : x=(8 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_8
  · have eq : x=(9 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_9
  · have eq : x=(10 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_10
  · have eq : x=(11 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_11
  · have eq : x=(12 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_12
  · have eq : x=(13 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_13
  · have eq : x=(14 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_14
  · have eq : x=(15 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_15
  · have eq : x=(16 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_16
  · have eq : x=(17 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_17
  · have eq : x=(18 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_2_18

private theorem block_3 : ∀ x : Fin 19, ∀ a b c d e f : Fin 2,
    Gate (3 : Fin 5) x a b c d e f := by
  intro x
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have h := x.isLt
    omega
  rcases values with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : x=(0 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_0
  · have eq : x=(1 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_1
  · have eq : x=(2 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_2
  · have eq : x=(3 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_3
  · have eq : x=(4 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_4
  · have eq : x=(5 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_5
  · have eq : x=(6 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_6
  · have eq : x=(7 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_7
  · have eq : x=(8 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_8
  · have eq : x=(9 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_9
  · have eq : x=(10 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_10
  · have eq : x=(11 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_11
  · have eq : x=(12 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_12
  · have eq : x=(13 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_13
  · have eq : x=(14 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_14
  · have eq : x=(15 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_15
  · have eq : x=(16 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_16
  · have eq : x=(17 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_17
  · have eq : x=(18 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_3_18

private theorem block_4 : ∀ x : Fin 19, ∀ a b c d e f : Fin 2,
    Gate (4 : Fin 5) x a b c d e f := by
  intro x
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have h := x.isLt
    omega
  rcases values with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : x=(0 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_0
  · have eq : x=(1 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_1
  · have eq : x=(2 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_2
  · have eq : x=(3 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_3
  · have eq : x=(4 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_4
  · have eq : x=(5 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_5
  · have eq : x=(6 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_6
  · have eq : x=(7 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_7
  · have eq : x=(8 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_8
  · have eq : x=(9 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_9
  · have eq : x=(10 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_10
  · have eq : x=(11 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_11
  · have eq : x=(12 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_12
  · have eq : x=(13 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_13
  · have eq : x=(14 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_14
  · have eq : x=(15 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_15
  · have eq : x=(16 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_16
  · have eq : x=(17 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_17
  · have eq : x=(18 : Fin 19) := Fin.ext h
    rw [eq]
    exact cell_4_18

theorem certificate : ∀ j : Fin 5, ∀ x : Fin 19, ∀ a b c d e f : Fin 2,
    Gate j x a b c d e f := by
  intro j
  have values : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 := by
    have h := j.isLt
    omega
  rcases values with h | h | h | h | h
  · have eq : j=(0 : Fin 5) := Fin.ext h
    rw [eq]
    exact block_0
  · have eq : j=(1 : Fin 5) := Fin.ext h
    rw [eq]
    exact block_1
  · have eq : j=(2 : Fin 5) := Fin.ext h
    rw [eq]
    exact block_2
  · have eq : j=(3 : Fin 5) := Fin.ext h
    rw [eq]
    exact block_3
  · have eq : j=(4 : Fin 5) := Fin.ext h
    rw [eq]
    exact block_4

theorem cover_sixteen (x a : Nat) (h : SixthCover 16 x a) :
    (x=0 ∧ a=1) ∨ (x=5 ∧ a=0) := by
  simp only [SixthCover,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  omega

theorem cover_fourteen (x a : Nat) (h : SixthCover 14 x a) :
    (x=13 ∧ a=1) ∨ (x=18 ∧ a=0) ∨ (x=18 ∧ a=1) := by
  simp only [SixthCover,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  omega

#print axioms certificate
#print axioms cover_sixteen
#print axioms cover_fourteen
end W20ScalarT240.Terminal17HighSixth
