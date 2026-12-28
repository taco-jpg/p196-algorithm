import P196.W20ScalarT240.Terminal17FifteenEightNineAlgebra

namespace W20ScalarT240.Terminal17FifteenEightTen
open ExceptionalPrefix Terminal76Boundary Terminal17FifteenEightNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def next22 (a : Fin 2) : List Nat :=
  (step 21 [9,5,13,8,10,5] a.val).take 6
def next23 (a b : Fin 2) : List Nat :=
  (step 22 (next22 a) b.val).take 6
def next24 (a b c : Fin 2) : List Nat :=
  (step 23 (next23 a b) c.val).take 6

theorem fifth_ten_sixth_five_cut_zero (a b c d : Fin 2) :
    ((next24 a b c).getD 5 0+d.val)/10=0 := by
  revert a b c d
  decide +kernel

def SeventhPairs (y a : Nat) : Prop :=
  (y,a)∈[(10,0),(10,1),(12,0),(12,1),(13,0),(14,1),(15,0),(16,1),(17,0),(17,1)]

def SeventhGate (y : Fin 19) (a b c d e : Fin 2) : Prop :=
  (y.val+a.val)/10=1 →
  ((seven19 y a b).getD 6 0+c.val)/10=1 →
  ((six21 y a b c d).getD 5 0+e.val)/10=0 →
  (six21 y a b c d).getD 5 0≠5 →
  SeventhPairs y.val a.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y : Fin 19) (a b c d e : Fin 2) :
    Decidable (SeventhGate y a b c d e) := by
  unfold SeventhGate SeventhPairs
  infer_instance

private theorem cell_0 : ∀ a b c d e : Fin 2,
    SeventhGate (0 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_1 : ∀ a b c d e : Fin 2,
    SeventhGate (1 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_2 : ∀ a b c d e : Fin 2,
    SeventhGate (2 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_3 : ∀ a b c d e : Fin 2,
    SeventhGate (3 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_4 : ∀ a b c d e : Fin 2,
    SeventhGate (4 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_5 : ∀ a b c d e : Fin 2,
    SeventhGate (5 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_6 : ∀ a b c d e : Fin 2,
    SeventhGate (6 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_7 : ∀ a b c d e : Fin 2,
    SeventhGate (7 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_8 : ∀ a b c d e : Fin 2,
    SeventhGate (8 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_9 : ∀ a b c d e : Fin 2,
    SeventhGate (9 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_10 : ∀ a b c d e : Fin 2,
    SeventhGate (10 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_11 : ∀ a b c d e : Fin 2,
    SeventhGate (11 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_12 : ∀ a b c d e : Fin 2,
    SeventhGate (12 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_13 : ∀ a b c d e : Fin 2,
    SeventhGate (13 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_14 : ∀ a b c d e : Fin 2,
    SeventhGate (14 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_15 : ∀ a b c d e : Fin 2,
    SeventhGate (15 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_16 : ∀ a b c d e : Fin 2,
    SeventhGate (16 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_17 : ∀ a b c d e : Fin 2,
    SeventhGate (17 : Fin 19) a b c d e := by
  decide +kernel

private theorem cell_18 : ∀ a b c d e : Fin 2,
    SeventhGate (18 : Fin 19) a b c d e := by
  decide +kernel

theorem seventh_certificate (y : Fin 19) (a b c d e : Fin 2) :
    SeventhGate y a b c d e := by
  have values : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by
    have bound := y.isLt
    omega
  rcases values with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  · have yy : y=(0 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_0 a b c d e
  · have yy : y=(1 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_1 a b c d e
  · have yy : y=(2 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_2 a b c d e
  · have yy : y=(3 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_3 a b c d e
  · have yy : y=(4 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_4 a b c d e
  · have yy : y=(5 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_5 a b c d e
  · have yy : y=(6 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_6 a b c d e
  · have yy : y=(7 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_7 a b c d e
  · have yy : y=(8 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_8 a b c d e
  · have yy : y=(9 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_9 a b c d e
  · have yy : y=(10 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_10 a b c d e
  · have yy : y=(11 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_11 a b c d e
  · have yy : y=(12 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_12 a b c d e
  · have yy : y=(13 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_13 a b c d e
  · have yy : y=(14 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_14 a b c d e
  · have yy : y=(15 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_15 a b c d e
  · have yy : y=(16 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_16 a b c d e
  · have yy : y=(17 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_17 a b c d e
  · have yy : y=(18 : Fin 19) := Fin.ext v
    rw [yy]
    exact cell_18 a b c d e

private theorem seventh_alternatives (y a : Nat) (p : SeventhPairs y a) :
    (y=10 ∧ a=0) ∨ (y=10 ∧ a=1) ∨ (y=12 ∧ a=0) ∨
    (y=12 ∧ a=1) ∨ (y=13 ∧ a=0) ∨ (y=14 ∧ a=1) ∨
    (y=15 ∧ a=0) ∨ (y=16 ∧ a=1) ∨ (y=17 ∧ a=0) ∨ (y=17 ∧ a=1) := by
  simpa only [SeventhPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] using p

theorem seventh_lower (y a : Nat) (p : SeventhPairs y a) : 10≤y := by
  have alternatives := seventh_alternatives y a p
  omega

theorem seventh_fourteen_carry (y a : Nat) (p : SeventhPairs y a) (hy : y=14) :
    a=1 := by
  have alternatives := seventh_alternatives y a p
  omega

#print axioms fifth_ten_sixth_five_cut_zero
#print axioms seventh_certificate
#print axioms seventh_lower
#print axioms seventh_fourteen_carry
end W20ScalarT240.Terminal17FifteenEightTen
