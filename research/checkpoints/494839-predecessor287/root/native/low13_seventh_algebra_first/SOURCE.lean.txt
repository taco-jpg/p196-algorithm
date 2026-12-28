import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal13SevenNineSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,9,x.val] a.val).take 7
def row15 (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (row14 x a) b.val).take 7
def row16 (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 x a b) c.val).take 7
def row17 (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 x a b c) d.val).take 6

/-- All arguments are scalar values of distinct actual cuts in the caller.
The phase14/16 bits remain free in the selected cases. -/
def Selected (x a c e n : Nat) : Prop :=
  (x=15 ∧ a=1 ∧ c=1 ∧ e=1 ∧ n=9) ∨
  (x=16 ∧ a=0 ∧ c=0 ∧ n=10) ∨
  (x=16 ∧ a=0 ∧ c=1 ∧ n=11) ∨
  (x=16 ∧ a=1 ∧ c=0 ∧ n=12) ∨
  (x=18 ∧ a=0 ∧ c=0 ∧ e=1 ∧ n=9) ∨
  (x=18 ∧ a=0 ∧ c=1 ∧ n=10) ∨
  (x=18 ∧ a=1 ∧ c=0 ∧ n=11) ∨
  (x=18 ∧ a=1 ∧ c=1 ∧ n=12)

def Gate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row14 x a).getD 6 0+b.val)/10=1 →
  ((row15 x a b).getD 6 0+c.val)/10=0 →
  ((row17 x a b c d).getD 5 0+e.val)/10=1 →
  Selected x.val a.val c.val e.val ((row17 x a b c d).getD 5 0)

private theorem at_0 :
    ∀ a b c d e : Fin 2, Gate (0 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_1 :
    ∀ a b c d e : Fin 2, Gate (1 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_2 :
    ∀ a b c d e : Fin 2, Gate (2 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_3 :
    ∀ a b c d e : Fin 2, Gate (3 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_4 :
    ∀ a b c d e : Fin 2, Gate (4 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_5 :
    ∀ a b c d e : Fin 2, Gate (5 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_6 :
    ∀ a b c d e : Fin 2, Gate (6 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_7 :
    ∀ a b c d e : Fin 2, Gate (7 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_8 :
    ∀ a b c d e : Fin 2, Gate (8 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_9 :
    ∀ a b c d e : Fin 2, Gate (9 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_10 :
    ∀ a b c d e : Fin 2, Gate (10 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_11 :
    ∀ a b c d e : Fin 2, Gate (11 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_12 :
    ∀ a b c d e : Fin 2, Gate (12 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_13 :
    ∀ a b c d e : Fin 2, Gate (13 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_14 :
    ∀ a b c d e : Fin 2, Gate (14 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_15 :
    ∀ a b c d e : Fin 2, Gate (15 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_16 :
    ∀ a b c d e : Fin 2, Gate (16 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_17 :
    ∀ a b c d e : Fin 2, Gate (17 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem at_18 :
    ∀ a b c d e : Fin 2, Gate (18 : Fin 19) a b c d e := by
  unfold Gate Selected
  decide +kernel

private theorem all_gates (x : Fin 19) (a b c d e : Fin 2) :
    Gate x a b c d e := by
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound := x.isLt
    omega
  rcases values with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have xx : x=(0 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_0 a b c d e
  · have xx : x=(1 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_1 a b c d e
  · have xx : x=(2 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_2 a b c d e
  · have xx : x=(3 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_3 a b c d e
  · have xx : x=(4 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_4 a b c d e
  · have xx : x=(5 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_5 a b c d e
  · have xx : x=(6 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_6 a b c d e
  · have xx : x=(7 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_7 a b c d e
  · have xx : x=(8 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_8 a b c d e
  · have xx : x=(9 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_9 a b c d e
  · have xx : x=(10 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_10 a b c d e
  · have xx : x=(11 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_11 a b c d e
  · have xx : x=(12 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_12 a b c d e
  · have xx : x=(13 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_13 a b c d e
  · have xx : x=(14 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_14 a b c d e
  · have xx : x=(15 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_15 a b c d e
  · have xx : x=(16 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_16 a b c d e
  · have xx : x=(17 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_17 a b c d e
  · have xx : x=(18 : Fin 19) := Fin.ext hx
    rw [xx]
    exact at_18 a b c d e

theorem certificate (x : Fin 19) (a b c d e : Fin 2)
    (gate13 : (x.val+a.val)/10=1)
    (gate14 : ((row14 x a).getD 6 0+b.val)/10=1)
    (gate15 : ((row15 x a b).getD 6 0+c.val)/10=0)
    (gate17 : ((row17 x a b c d).getD 5 0+e.val)/10=1) :
    Selected x.val a.val c.val e.val ((row17 x a b c d).getD 5 0) := by
  exact all_gates x a b c d e gate13 gate14 gate15 gate17

theorem selected_values (x a c e n : Nat) (h : Selected x a c e n) :
    (x=15 ∨ x=16 ∨ x=18) ∧ (n=9 ∨ n=10 ∨ n=11 ∨ n=12) := by
  rcases h with h | h | h | h | h | h | h | h <;> omega

theorem selected_fifteen (a c e n : Nat) (h : Selected 15 a c e n) :
    a=1 ∧ c=1 ∧ e=1 ∧ n=9 := by
  rcases h with h | h | h | h | h | h | h | h <;> omega

#print axioms certificate
#print axioms selected_values
#print axioms selected_fifteen
end W20ScalarT240.Terminal13SevenNineSeventh
