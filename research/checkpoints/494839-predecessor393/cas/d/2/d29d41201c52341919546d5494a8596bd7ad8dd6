import P196.W20ScalarT240.Terminal49HighWidthEightAlgebra
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal49HighWidthNine
open Terminal49HighWidthEight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def source49 (base : Nat) (x y : Fin 19) : List Nat :=
  [10,3,9,13,9,x.val,y.val,scalar (base+49)]
def row54 (base : Nat) (x y : Fin 19) : List Nat :=
  physicalNext 8 (base+53) (row53 8 base (source49 base x y))

/-- Global scalar-tail facts are reused as premises on the SAME rows.
Only the new physical width8 case is enumerated. -/
private def Gate (b : Fin 3) (x y : Fin 19) : Prop :=
  pathB 8 (80*b.val) (source49 (80*b.val) x y)=true →
  edgeB 8 (80*b.val+53)
    (row53 8 (80*b.val) (source49 (80*b.val) x y))
    (row54 (80*b.val) x y)=true →
  tailDigit 8 (row53 8 (80*b.val) (source49 (80*b.val) x y))=scalar (80*b.val+53) →
  tailDigit 8 (row54 (80*b.val) x y)=scalar (80*b.val+54) →
  False

private instance (b : Fin 3) (x y : Fin 19) : Decidable (Gate b x y) := by
  unfold Gate
  infer_instance

private theorem cell_0_0 : ∀ y : Fin 19, Gate 0 0 y := by
  decide +kernel

private theorem cell_0_1 : ∀ y : Fin 19, Gate 0 1 y := by
  decide +kernel

private theorem cell_0_2 : ∀ y : Fin 19, Gate 0 2 y := by
  decide +kernel

private theorem cell_0_3 : ∀ y : Fin 19, Gate 0 3 y := by
  decide +kernel

private theorem cell_0_4 : ∀ y : Fin 19, Gate 0 4 y := by
  decide +kernel

private theorem cell_0_5 : ∀ y : Fin 19, Gate 0 5 y := by
  decide +kernel

private theorem cell_0_6 : ∀ y : Fin 19, Gate 0 6 y := by
  decide +kernel

private theorem cell_0_7 : ∀ y : Fin 19, Gate 0 7 y := by
  decide +kernel

private theorem cell_0_8 : ∀ y : Fin 19, Gate 0 8 y := by
  decide +kernel

private theorem cell_0_9 : ∀ y : Fin 19, Gate 0 9 y := by
  decide +kernel

private theorem cell_0_10 : ∀ y : Fin 19, Gate 0 10 y := by
  decide +kernel

private theorem cell_0_11 : ∀ y : Fin 19, Gate 0 11 y := by
  decide +kernel

private theorem cell_0_12 : ∀ y : Fin 19, Gate 0 12 y := by
  decide +kernel

private theorem cell_0_13 : ∀ y : Fin 19, Gate 0 13 y := by
  decide +kernel

private theorem cell_0_14 : ∀ y : Fin 19, Gate 0 14 y := by
  decide +kernel

private theorem cell_0_15 : ∀ y : Fin 19, Gate 0 15 y := by
  decide +kernel

private theorem cell_0_16 : ∀ y : Fin 19, Gate 0 16 y := by
  decide +kernel

private theorem cell_0_17 : ∀ y : Fin 19, Gate 0 17 y := by
  decide +kernel

private theorem cell_0_18 : ∀ y : Fin 19, Gate 0 18 y := by
  decide +kernel

private theorem cell_1_0 : ∀ y : Fin 19, Gate 1 0 y := by
  decide +kernel

private theorem cell_1_1 : ∀ y : Fin 19, Gate 1 1 y := by
  decide +kernel

private theorem cell_1_2 : ∀ y : Fin 19, Gate 1 2 y := by
  decide +kernel

private theorem cell_1_3 : ∀ y : Fin 19, Gate 1 3 y := by
  decide +kernel

private theorem cell_1_4 : ∀ y : Fin 19, Gate 1 4 y := by
  decide +kernel

private theorem cell_1_5 : ∀ y : Fin 19, Gate 1 5 y := by
  decide +kernel

private theorem cell_1_6 : ∀ y : Fin 19, Gate 1 6 y := by
  decide +kernel

private theorem cell_1_7 : ∀ y : Fin 19, Gate 1 7 y := by
  decide +kernel

private theorem cell_1_8 : ∀ y : Fin 19, Gate 1 8 y := by
  decide +kernel

private theorem cell_1_9 : ∀ y : Fin 19, Gate 1 9 y := by
  decide +kernel

private theorem cell_1_10 : ∀ y : Fin 19, Gate 1 10 y := by
  decide +kernel

private theorem cell_1_11 : ∀ y : Fin 19, Gate 1 11 y := by
  decide +kernel

private theorem cell_1_12 : ∀ y : Fin 19, Gate 1 12 y := by
  decide +kernel

private theorem cell_1_13 : ∀ y : Fin 19, Gate 1 13 y := by
  decide +kernel

private theorem cell_1_14 : ∀ y : Fin 19, Gate 1 14 y := by
  decide +kernel

private theorem cell_1_15 : ∀ y : Fin 19, Gate 1 15 y := by
  decide +kernel

private theorem cell_1_16 : ∀ y : Fin 19, Gate 1 16 y := by
  decide +kernel

private theorem cell_1_17 : ∀ y : Fin 19, Gate 1 17 y := by
  decide +kernel

private theorem cell_1_18 : ∀ y : Fin 19, Gate 1 18 y := by
  decide +kernel

private theorem cell_2_0 : ∀ y : Fin 19, Gate 2 0 y := by
  decide +kernel

private theorem cell_2_1 : ∀ y : Fin 19, Gate 2 1 y := by
  decide +kernel

private theorem cell_2_2 : ∀ y : Fin 19, Gate 2 2 y := by
  decide +kernel

private theorem cell_2_3 : ∀ y : Fin 19, Gate 2 3 y := by
  decide +kernel

private theorem cell_2_4 : ∀ y : Fin 19, Gate 2 4 y := by
  decide +kernel

private theorem cell_2_5 : ∀ y : Fin 19, Gate 2 5 y := by
  decide +kernel

private theorem cell_2_6 : ∀ y : Fin 19, Gate 2 6 y := by
  decide +kernel

private theorem cell_2_7 : ∀ y : Fin 19, Gate 2 7 y := by
  decide +kernel

private theorem cell_2_8 : ∀ y : Fin 19, Gate 2 8 y := by
  decide +kernel

private theorem cell_2_9 : ∀ y : Fin 19, Gate 2 9 y := by
  decide +kernel

private theorem cell_2_10 : ∀ y : Fin 19, Gate 2 10 y := by
  decide +kernel

private theorem cell_2_11 : ∀ y : Fin 19, Gate 2 11 y := by
  decide +kernel

private theorem cell_2_12 : ∀ y : Fin 19, Gate 2 12 y := by
  decide +kernel

private theorem cell_2_13 : ∀ y : Fin 19, Gate 2 13 y := by
  decide +kernel

private theorem cell_2_14 : ∀ y : Fin 19, Gate 2 14 y := by
  decide +kernel

private theorem cell_2_15 : ∀ y : Fin 19, Gate 2 15 y := by
  decide +kernel

private theorem cell_2_16 : ∀ y : Fin 19, Gate 2 16 y := by
  decide +kernel

private theorem cell_2_17 : ∀ y : Fin 19, Gate 2 17 y := by
  decide +kernel

private theorem cell_2_18 : ∀ y : Fin 19, Gate 2 18 y := by
  decide +kernel

private theorem base_0 (x y : Fin 19) : Gate 0 x y := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ex : x=(0 : Fin 19) := Fin.ext h0
    simpa only [ex] using cell_0_0 y
  · have ex : x=(1 : Fin 19) := Fin.ext h1
    simpa only [ex] using cell_0_1 y
  · have ex : x=(2 : Fin 19) := Fin.ext h2
    simpa only [ex] using cell_0_2 y
  · have ex : x=(3 : Fin 19) := Fin.ext h3
    simpa only [ex] using cell_0_3 y
  · have ex : x=(4 : Fin 19) := Fin.ext h4
    simpa only [ex] using cell_0_4 y
  · have ex : x=(5 : Fin 19) := Fin.ext h5
    simpa only [ex] using cell_0_5 y
  · have ex : x=(6 : Fin 19) := Fin.ext h6
    simpa only [ex] using cell_0_6 y
  · have ex : x=(7 : Fin 19) := Fin.ext h7
    simpa only [ex] using cell_0_7 y
  · have ex : x=(8 : Fin 19) := Fin.ext h8
    simpa only [ex] using cell_0_8 y
  · have ex : x=(9 : Fin 19) := Fin.ext h9
    simpa only [ex] using cell_0_9 y
  · have ex : x=(10 : Fin 19) := Fin.ext h10
    simpa only [ex] using cell_0_10 y
  · have ex : x=(11 : Fin 19) := Fin.ext h11
    simpa only [ex] using cell_0_11 y
  · have ex : x=(12 : Fin 19) := Fin.ext h12
    simpa only [ex] using cell_0_12 y
  · have ex : x=(13 : Fin 19) := Fin.ext h13
    simpa only [ex] using cell_0_13 y
  · have ex : x=(14 : Fin 19) := Fin.ext h14
    simpa only [ex] using cell_0_14 y
  · have ex : x=(15 : Fin 19) := Fin.ext h15
    simpa only [ex] using cell_0_15 y
  · have ex : x=(16 : Fin 19) := Fin.ext h16
    simpa only [ex] using cell_0_16 y
  · have ex : x=(17 : Fin 19) := Fin.ext h17
    simpa only [ex] using cell_0_17 y
  · have ex : x=(18 : Fin 19) := Fin.ext h18
    simpa only [ex] using cell_0_18 y

private theorem base_1 (x y : Fin 19) : Gate 1 x y := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ex : x=(0 : Fin 19) := Fin.ext h0
    simpa only [ex] using cell_1_0 y
  · have ex : x=(1 : Fin 19) := Fin.ext h1
    simpa only [ex] using cell_1_1 y
  · have ex : x=(2 : Fin 19) := Fin.ext h2
    simpa only [ex] using cell_1_2 y
  · have ex : x=(3 : Fin 19) := Fin.ext h3
    simpa only [ex] using cell_1_3 y
  · have ex : x=(4 : Fin 19) := Fin.ext h4
    simpa only [ex] using cell_1_4 y
  · have ex : x=(5 : Fin 19) := Fin.ext h5
    simpa only [ex] using cell_1_5 y
  · have ex : x=(6 : Fin 19) := Fin.ext h6
    simpa only [ex] using cell_1_6 y
  · have ex : x=(7 : Fin 19) := Fin.ext h7
    simpa only [ex] using cell_1_7 y
  · have ex : x=(8 : Fin 19) := Fin.ext h8
    simpa only [ex] using cell_1_8 y
  · have ex : x=(9 : Fin 19) := Fin.ext h9
    simpa only [ex] using cell_1_9 y
  · have ex : x=(10 : Fin 19) := Fin.ext h10
    simpa only [ex] using cell_1_10 y
  · have ex : x=(11 : Fin 19) := Fin.ext h11
    simpa only [ex] using cell_1_11 y
  · have ex : x=(12 : Fin 19) := Fin.ext h12
    simpa only [ex] using cell_1_12 y
  · have ex : x=(13 : Fin 19) := Fin.ext h13
    simpa only [ex] using cell_1_13 y
  · have ex : x=(14 : Fin 19) := Fin.ext h14
    simpa only [ex] using cell_1_14 y
  · have ex : x=(15 : Fin 19) := Fin.ext h15
    simpa only [ex] using cell_1_15 y
  · have ex : x=(16 : Fin 19) := Fin.ext h16
    simpa only [ex] using cell_1_16 y
  · have ex : x=(17 : Fin 19) := Fin.ext h17
    simpa only [ex] using cell_1_17 y
  · have ex : x=(18 : Fin 19) := Fin.ext h18
    simpa only [ex] using cell_1_18 y

private theorem base_2 (x y : Fin 19) : Gate 2 x y := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ex : x=(0 : Fin 19) := Fin.ext h0
    simpa only [ex] using cell_2_0 y
  · have ex : x=(1 : Fin 19) := Fin.ext h1
    simpa only [ex] using cell_2_1 y
  · have ex : x=(2 : Fin 19) := Fin.ext h2
    simpa only [ex] using cell_2_2 y
  · have ex : x=(3 : Fin 19) := Fin.ext h3
    simpa only [ex] using cell_2_3 y
  · have ex : x=(4 : Fin 19) := Fin.ext h4
    simpa only [ex] using cell_2_4 y
  · have ex : x=(5 : Fin 19) := Fin.ext h5
    simpa only [ex] using cell_2_5 y
  · have ex : x=(6 : Fin 19) := Fin.ext h6
    simpa only [ex] using cell_2_6 y
  · have ex : x=(7 : Fin 19) := Fin.ext h7
    simpa only [ex] using cell_2_7 y
  · have ex : x=(8 : Fin 19) := Fin.ext h8
    simpa only [ex] using cell_2_8 y
  · have ex : x=(9 : Fin 19) := Fin.ext h9
    simpa only [ex] using cell_2_9 y
  · have ex : x=(10 : Fin 19) := Fin.ext h10
    simpa only [ex] using cell_2_10 y
  · have ex : x=(11 : Fin 19) := Fin.ext h11
    simpa only [ex] using cell_2_11 y
  · have ex : x=(12 : Fin 19) := Fin.ext h12
    simpa only [ex] using cell_2_12 y
  · have ex : x=(13 : Fin 19) := Fin.ext h13
    simpa only [ex] using cell_2_13 y
  · have ex : x=(14 : Fin 19) := Fin.ext h14
    simpa only [ex] using cell_2_14 y
  · have ex : x=(15 : Fin 19) := Fin.ext h15
    simpa only [ex] using cell_2_15 y
  · have ex : x=(16 : Fin 19) := Fin.ext h16
    simpa only [ex] using cell_2_16 y
  · have ex : x=(17 : Fin 19) := Fin.ext h17
    simpa only [ex] using cell_2_17 y
  · have ex : x=(18 : Fin 19) := Fin.ext h18
    simpa only [ex] using cell_2_18 y

theorem width_eight : ∀ b : Fin 3, ∀ x y : Fin 19, Gate b x y := by
  intro b x y
  have hb : b.val=0 ∨ b.val=1 ∨ b.val=2 := by omega
  rcases hb with h0 | h1 | h2
  · have eb : b=(0 : Fin 3) := Fin.ext h0
    simpa only [eb] using base_0 x y
  · have eb : b=(1 : Fin 3) := Fin.ext h1
    simpa only [eb] using base_1 x y
  · have eb : b=(2 : Fin 3) := Fin.ext h2
    simpa only [eb] using base_2 x y

#print axioms width_eight
end W20ScalarT240.Terminal49HighWidthNine
