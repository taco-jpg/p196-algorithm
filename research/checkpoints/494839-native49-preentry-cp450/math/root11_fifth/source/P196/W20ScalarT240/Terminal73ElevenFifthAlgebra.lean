import P196.W20ScalarT240.Terminal73ElevenShiftedRefinedAlgebra

namespace W20ScalarT240.Terminal73ElevenFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (w z : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,11,w.val,z.val] a.val).take 5
def row75 (w z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 w z a) b.val).take 5
def row76 (w z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 75 (row75 w z a b) c.val).take 5
def row77 (w z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 w z a b c) d.val).take 4
def row78 (w z : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 77 (row77 w z a b c d) e.val).take 4
def row79 (w z : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 w z a b c d e) f.val).take 4
def row80 (w z : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 w z a b c d e f) g.val).take 4

/-- Every Gate equation is supplied from the same actual row history.
The final implications reuse established next-base fourth-column guards. -/
def Gate (w z : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  (z.val+a.val)/10=(if w.val=3 then 1 else 0) ∧
  (w.val=4 ∨ w.val=9 → ((row74 w z a).getD 4 0+b.val)/10=1) ∧
  ((row75 w z a b).getD 2 0+
    ((row75 w z a b).getD 3 0+
      ((row75 w z a b).getD 4 0+c.val)/10)/10)/10=1 ∧
  (row78 w z a b c d e).take 2=[7,4] ∧
  (row80 w z a b c d e f g).take 2=[17,3] ∧
  (row80 w z a b c d e f g).getD 2 0∈[1,6] ∧
  ((row80 w z a b c d e f g).getD 2 0=1 →
    (row80 w z a b c d e f g).getD 3 0≠9) ∧
  ((row80 w z a b c d e f g).getD 2 0=6 →
    (row80 w z a b c d e f g).getD 3 0∈[0,1,2,10,11])

def Selected (w z : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  (w.val=3 ∧ z.val∈[11,13,14,15,16,17,18] ∧
      (row80 w z a b c d e f g).getD 2 0=6) ∨
  (w.val=4 ∧ z.val∈[5,6,7,8,9] ∧
      (row80 w z a b c d e f g).getD 2 0=1) ∨
  (w.val=8 ∧ z.val∈[1,3,4,5,6,7,8] ∧
      (row80 w z a b c d e f g).getD 2 0=6) ∨
  (w.val=9 ∧ z.val∈[4,5,6,7,8] ∧
      (row80 w z a b c d e f g).getD 2 0=1)

private theorem checked_3_0 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (0 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (0 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_1 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (1 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (1 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_2 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (2 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (2 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_3 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (3 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (3 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_4 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (4 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (4 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_5 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (5 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (5 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_6 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (6 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (6 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_7 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (7 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (7 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_8 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (8 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (8 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_9 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (9 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (9 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_10 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (10 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (10 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_11 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (11 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (11 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_12 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (12 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (12 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_13 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (13 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (13 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_14 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (14 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (14 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_15 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (15 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (15 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_16 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (16 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (16 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_17 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (17 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (17 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3_18 : ∀ a b c d e f g : Fin 2,
    Gate (3 : Fin 19) (18 : Fin 19) a b c d e f g →
      Selected (3 : Fin 19) (18 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_3 (z : Fin 19) (a b c d e f g : Fin 2)
    (gate : Gate (3 : Fin 19) z a b c d e f g) :
    Selected (3 : Fin 19) z a b c d e f g := by
  have hz := z.isLt
  have options : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases options with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ze : z=(0 : Fin 19) := Fin.ext h0
    subst z
    exact checked_3_0 a b c d e f g gate
  · have ze : z=(1 : Fin 19) := Fin.ext h1
    subst z
    exact checked_3_1 a b c d e f g gate
  · have ze : z=(2 : Fin 19) := Fin.ext h2
    subst z
    exact checked_3_2 a b c d e f g gate
  · have ze : z=(3 : Fin 19) := Fin.ext h3
    subst z
    exact checked_3_3 a b c d e f g gate
  · have ze : z=(4 : Fin 19) := Fin.ext h4
    subst z
    exact checked_3_4 a b c d e f g gate
  · have ze : z=(5 : Fin 19) := Fin.ext h5
    subst z
    exact checked_3_5 a b c d e f g gate
  · have ze : z=(6 : Fin 19) := Fin.ext h6
    subst z
    exact checked_3_6 a b c d e f g gate
  · have ze : z=(7 : Fin 19) := Fin.ext h7
    subst z
    exact checked_3_7 a b c d e f g gate
  · have ze : z=(8 : Fin 19) := Fin.ext h8
    subst z
    exact checked_3_8 a b c d e f g gate
  · have ze : z=(9 : Fin 19) := Fin.ext h9
    subst z
    exact checked_3_9 a b c d e f g gate
  · have ze : z=(10 : Fin 19) := Fin.ext h10
    subst z
    exact checked_3_10 a b c d e f g gate
  · have ze : z=(11 : Fin 19) := Fin.ext h11
    subst z
    exact checked_3_11 a b c d e f g gate
  · have ze : z=(12 : Fin 19) := Fin.ext h12
    subst z
    exact checked_3_12 a b c d e f g gate
  · have ze : z=(13 : Fin 19) := Fin.ext h13
    subst z
    exact checked_3_13 a b c d e f g gate
  · have ze : z=(14 : Fin 19) := Fin.ext h14
    subst z
    exact checked_3_14 a b c d e f g gate
  · have ze : z=(15 : Fin 19) := Fin.ext h15
    subst z
    exact checked_3_15 a b c d e f g gate
  · have ze : z=(16 : Fin 19) := Fin.ext h16
    subst z
    exact checked_3_16 a b c d e f g gate
  · have ze : z=(17 : Fin 19) := Fin.ext h17
    subst z
    exact checked_3_17 a b c d e f g gate
  · have ze : z=(18 : Fin 19) := Fin.ext h18
    subst z
    exact checked_3_18 a b c d e f g gate

private theorem checked_4_0 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (0 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (0 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_1 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (1 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (1 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_2 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (2 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (2 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_3 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (3 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (3 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_4 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (4 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (4 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_5 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (5 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (5 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_6 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (6 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (6 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_7 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (7 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (7 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_8 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (8 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (8 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_9 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (9 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (9 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_10 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (10 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (10 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_11 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (11 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (11 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_12 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (12 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (12 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_13 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (13 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (13 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_14 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (14 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (14 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_15 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (15 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (15 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_16 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (16 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (16 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_17 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (17 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (17 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4_18 : ∀ a b c d e f g : Fin 2,
    Gate (4 : Fin 19) (18 : Fin 19) a b c d e f g →
      Selected (4 : Fin 19) (18 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_4 (z : Fin 19) (a b c d e f g : Fin 2)
    (gate : Gate (4 : Fin 19) z a b c d e f g) :
    Selected (4 : Fin 19) z a b c d e f g := by
  have hz := z.isLt
  have options : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases options with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ze : z=(0 : Fin 19) := Fin.ext h0
    subst z
    exact checked_4_0 a b c d e f g gate
  · have ze : z=(1 : Fin 19) := Fin.ext h1
    subst z
    exact checked_4_1 a b c d e f g gate
  · have ze : z=(2 : Fin 19) := Fin.ext h2
    subst z
    exact checked_4_2 a b c d e f g gate
  · have ze : z=(3 : Fin 19) := Fin.ext h3
    subst z
    exact checked_4_3 a b c d e f g gate
  · have ze : z=(4 : Fin 19) := Fin.ext h4
    subst z
    exact checked_4_4 a b c d e f g gate
  · have ze : z=(5 : Fin 19) := Fin.ext h5
    subst z
    exact checked_4_5 a b c d e f g gate
  · have ze : z=(6 : Fin 19) := Fin.ext h6
    subst z
    exact checked_4_6 a b c d e f g gate
  · have ze : z=(7 : Fin 19) := Fin.ext h7
    subst z
    exact checked_4_7 a b c d e f g gate
  · have ze : z=(8 : Fin 19) := Fin.ext h8
    subst z
    exact checked_4_8 a b c d e f g gate
  · have ze : z=(9 : Fin 19) := Fin.ext h9
    subst z
    exact checked_4_9 a b c d e f g gate
  · have ze : z=(10 : Fin 19) := Fin.ext h10
    subst z
    exact checked_4_10 a b c d e f g gate
  · have ze : z=(11 : Fin 19) := Fin.ext h11
    subst z
    exact checked_4_11 a b c d e f g gate
  · have ze : z=(12 : Fin 19) := Fin.ext h12
    subst z
    exact checked_4_12 a b c d e f g gate
  · have ze : z=(13 : Fin 19) := Fin.ext h13
    subst z
    exact checked_4_13 a b c d e f g gate
  · have ze : z=(14 : Fin 19) := Fin.ext h14
    subst z
    exact checked_4_14 a b c d e f g gate
  · have ze : z=(15 : Fin 19) := Fin.ext h15
    subst z
    exact checked_4_15 a b c d e f g gate
  · have ze : z=(16 : Fin 19) := Fin.ext h16
    subst z
    exact checked_4_16 a b c d e f g gate
  · have ze : z=(17 : Fin 19) := Fin.ext h17
    subst z
    exact checked_4_17 a b c d e f g gate
  · have ze : z=(18 : Fin 19) := Fin.ext h18
    subst z
    exact checked_4_18 a b c d e f g gate

private theorem checked_8_0 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (0 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (0 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_1 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (1 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (1 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_2 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (2 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (2 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_3 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (3 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (3 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_4 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (4 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (4 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_5 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (5 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (5 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_6 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (6 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (6 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_7 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (7 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (7 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_8 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (8 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (8 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_9 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (9 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (9 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_10 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (10 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (10 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_11 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (11 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (11 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_12 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (12 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (12 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_13 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (13 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (13 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_14 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (14 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (14 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_15 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (15 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (15 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_16 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (16 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (16 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_17 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (17 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (17 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8_18 : ∀ a b c d e f g : Fin 2,
    Gate (8 : Fin 19) (18 : Fin 19) a b c d e f g →
      Selected (8 : Fin 19) (18 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_8 (z : Fin 19) (a b c d e f g : Fin 2)
    (gate : Gate (8 : Fin 19) z a b c d e f g) :
    Selected (8 : Fin 19) z a b c d e f g := by
  have hz := z.isLt
  have options : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases options with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ze : z=(0 : Fin 19) := Fin.ext h0
    subst z
    exact checked_8_0 a b c d e f g gate
  · have ze : z=(1 : Fin 19) := Fin.ext h1
    subst z
    exact checked_8_1 a b c d e f g gate
  · have ze : z=(2 : Fin 19) := Fin.ext h2
    subst z
    exact checked_8_2 a b c d e f g gate
  · have ze : z=(3 : Fin 19) := Fin.ext h3
    subst z
    exact checked_8_3 a b c d e f g gate
  · have ze : z=(4 : Fin 19) := Fin.ext h4
    subst z
    exact checked_8_4 a b c d e f g gate
  · have ze : z=(5 : Fin 19) := Fin.ext h5
    subst z
    exact checked_8_5 a b c d e f g gate
  · have ze : z=(6 : Fin 19) := Fin.ext h6
    subst z
    exact checked_8_6 a b c d e f g gate
  · have ze : z=(7 : Fin 19) := Fin.ext h7
    subst z
    exact checked_8_7 a b c d e f g gate
  · have ze : z=(8 : Fin 19) := Fin.ext h8
    subst z
    exact checked_8_8 a b c d e f g gate
  · have ze : z=(9 : Fin 19) := Fin.ext h9
    subst z
    exact checked_8_9 a b c d e f g gate
  · have ze : z=(10 : Fin 19) := Fin.ext h10
    subst z
    exact checked_8_10 a b c d e f g gate
  · have ze : z=(11 : Fin 19) := Fin.ext h11
    subst z
    exact checked_8_11 a b c d e f g gate
  · have ze : z=(12 : Fin 19) := Fin.ext h12
    subst z
    exact checked_8_12 a b c d e f g gate
  · have ze : z=(13 : Fin 19) := Fin.ext h13
    subst z
    exact checked_8_13 a b c d e f g gate
  · have ze : z=(14 : Fin 19) := Fin.ext h14
    subst z
    exact checked_8_14 a b c d e f g gate
  · have ze : z=(15 : Fin 19) := Fin.ext h15
    subst z
    exact checked_8_15 a b c d e f g gate
  · have ze : z=(16 : Fin 19) := Fin.ext h16
    subst z
    exact checked_8_16 a b c d e f g gate
  · have ze : z=(17 : Fin 19) := Fin.ext h17
    subst z
    exact checked_8_17 a b c d e f g gate
  · have ze : z=(18 : Fin 19) := Fin.ext h18
    subst z
    exact checked_8_18 a b c d e f g gate

private theorem checked_9_0 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (0 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (0 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_1 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (1 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (1 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_2 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (2 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (2 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_3 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (3 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (3 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_4 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (4 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (4 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_5 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (5 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (5 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_6 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (6 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (6 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_7 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (7 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (7 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_8 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (8 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (8 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_9 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (9 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (9 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_10 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (10 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (10 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_11 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (11 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (11 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_12 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (12 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (12 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_13 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (13 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (13 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_14 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (14 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (14 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_15 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (15 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (15 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_16 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (16 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (16 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_17 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (17 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (17 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9_18 : ∀ a b c d e f g : Fin 2,
    Gate (9 : Fin 19) (18 : Fin 19) a b c d e f g →
      Selected (9 : Fin 19) (18 : Fin 19) a b c d e f g := by
  unfold Gate Selected
  decide +kernel

private theorem checked_9 (z : Fin 19) (a b c d e f g : Fin 2)
    (gate : Gate (9 : Fin 19) z a b c d e f g) :
    Selected (9 : Fin 19) z a b c d e f g := by
  have hz := z.isLt
  have options : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases options with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · have ze : z=(0 : Fin 19) := Fin.ext h0
    subst z
    exact checked_9_0 a b c d e f g gate
  · have ze : z=(1 : Fin 19) := Fin.ext h1
    subst z
    exact checked_9_1 a b c d e f g gate
  · have ze : z=(2 : Fin 19) := Fin.ext h2
    subst z
    exact checked_9_2 a b c d e f g gate
  · have ze : z=(3 : Fin 19) := Fin.ext h3
    subst z
    exact checked_9_3 a b c d e f g gate
  · have ze : z=(4 : Fin 19) := Fin.ext h4
    subst z
    exact checked_9_4 a b c d e f g gate
  · have ze : z=(5 : Fin 19) := Fin.ext h5
    subst z
    exact checked_9_5 a b c d e f g gate
  · have ze : z=(6 : Fin 19) := Fin.ext h6
    subst z
    exact checked_9_6 a b c d e f g gate
  · have ze : z=(7 : Fin 19) := Fin.ext h7
    subst z
    exact checked_9_7 a b c d e f g gate
  · have ze : z=(8 : Fin 19) := Fin.ext h8
    subst z
    exact checked_9_8 a b c d e f g gate
  · have ze : z=(9 : Fin 19) := Fin.ext h9
    subst z
    exact checked_9_9 a b c d e f g gate
  · have ze : z=(10 : Fin 19) := Fin.ext h10
    subst z
    exact checked_9_10 a b c d e f g gate
  · have ze : z=(11 : Fin 19) := Fin.ext h11
    subst z
    exact checked_9_11 a b c d e f g gate
  · have ze : z=(12 : Fin 19) := Fin.ext h12
    subst z
    exact checked_9_12 a b c d e f g gate
  · have ze : z=(13 : Fin 19) := Fin.ext h13
    subst z
    exact checked_9_13 a b c d e f g gate
  · have ze : z=(14 : Fin 19) := Fin.ext h14
    subst z
    exact checked_9_14 a b c d e f g gate
  · have ze : z=(15 : Fin 19) := Fin.ext h15
    subst z
    exact checked_9_15 a b c d e f g gate
  · have ze : z=(16 : Fin 19) := Fin.ext h16
    subst z
    exact checked_9_16 a b c d e f g gate
  · have ze : z=(17 : Fin 19) := Fin.ext h17
    subst z
    exact checked_9_17 a b c d e f g gate
  · have ze : z=(18 : Fin 19) := Fin.ext h18
    subst z
    exact checked_9_18 a b c d e f g gate

theorem gate_selected (w z : Fin 19) (a b c d e f g : Fin 2)
    (hw : w.val∈[3,4,8,9]) (gate : Gate w z a b c d e f g) :
    Selected w z a b c d e f g := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h3 | h4 | h8 | h9
  · have we : w=(3 : Fin 19) := Fin.ext h3
    subst w
    exact checked_3 z a b c d e f g gate
  · have we : w=(4 : Fin 19) := Fin.ext h4
    subst w
    exact checked_4 z a b c d e f g gate
  · have we : w=(8 : Fin 19) := Fin.ext h8
    subst w
    exact checked_8 z a b c d e f g gate
  · have we : w=(9 : Fin 19) := Fin.ext h9
    subst w
    exact checked_9 z a b c d e f g gate

#print axioms gate_selected
end W20ScalarT240.Terminal73ElevenFifth
