import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61FourteenEightOneSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,6,8,14,8,1,y.val] a.val).take 7
def row63 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 y a) b.val).take 7
def row64 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 y a b) c.val).take 7
def row65 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 y a b c) d.val).take 6

theorem row65_literal : ∀ (y : Fin 19) (a b c d : Fin 2),
    (y.val+a.val)/10=0 →
    row65 y a b c d=
      [5,13,8,10,(row65 y a b c d).getD 4 0,(row65 y a b c d).getD 5 0] := by
  decide +kernel

def Selected (y a c u x : Nat) : Prop :=
  y∈[0,1,2,3,5,6,7,8] ∧
  (u=6 ∨ (u=7 ∧ ((y=3 ∧ a=1) ∨ (y=8 ∧ a=0)) ∧ c=1 ∧ x∈[11,12]))

def Gate (y : Fin 19) (a b c d k : Fin 2) : Prop :=
  (y.val+a.val)/10=0 ∧
  ((row65 y a b c d).getD 4 0=7 →
    ((row65 y a b c d).getD 5 0+k.val)/10=1)

private theorem cell0 : ∀ a b c d k : Fin 2,
    Gate (0 : Fin 19) a b c d k →
    Selected 0 a.val c.val ((row65 0 a b c d).getD 4 0)
      ((row65 0 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell1 : ∀ a b c d k : Fin 2,
    Gate (1 : Fin 19) a b c d k →
    Selected 1 a.val c.val ((row65 1 a b c d).getD 4 0)
      ((row65 1 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell2 : ∀ a b c d k : Fin 2,
    Gate (2 : Fin 19) a b c d k →
    Selected 2 a.val c.val ((row65 2 a b c d).getD 4 0)
      ((row65 2 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell3 : ∀ a b c d k : Fin 2,
    Gate (3 : Fin 19) a b c d k →
    Selected 3 a.val c.val ((row65 3 a b c d).getD 4 0)
      ((row65 3 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell4 : ∀ a b c d k : Fin 2,
    Gate (4 : Fin 19) a b c d k →
    Selected 4 a.val c.val ((row65 4 a b c d).getD 4 0)
      ((row65 4 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell5 : ∀ a b c d k : Fin 2,
    Gate (5 : Fin 19) a b c d k →
    Selected 5 a.val c.val ((row65 5 a b c d).getD 4 0)
      ((row65 5 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell6 : ∀ a b c d k : Fin 2,
    Gate (6 : Fin 19) a b c d k →
    Selected 6 a.val c.val ((row65 6 a b c d).getD 4 0)
      ((row65 6 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell7 : ∀ a b c d k : Fin 2,
    Gate (7 : Fin 19) a b c d k →
    Selected 7 a.val c.val ((row65 7 a b c d).getD 4 0)
      ((row65 7 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell8 : ∀ a b c d k : Fin 2,
    Gate (8 : Fin 19) a b c d k →
    Selected 8 a.val c.val ((row65 8 a b c d).getD 4 0)
      ((row65 8 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell9 : ∀ a b c d k : Fin 2,
    Gate (9 : Fin 19) a b c d k →
    Selected 9 a.val c.val ((row65 9 a b c d).getD 4 0)
      ((row65 9 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell10 : ∀ a b c d k : Fin 2,
    Gate (10 : Fin 19) a b c d k →
    Selected 10 a.val c.val ((row65 10 a b c d).getD 4 0)
      ((row65 10 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell11 : ∀ a b c d k : Fin 2,
    Gate (11 : Fin 19) a b c d k →
    Selected 11 a.val c.val ((row65 11 a b c d).getD 4 0)
      ((row65 11 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell12 : ∀ a b c d k : Fin 2,
    Gate (12 : Fin 19) a b c d k →
    Selected 12 a.val c.val ((row65 12 a b c d).getD 4 0)
      ((row65 12 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell13 : ∀ a b c d k : Fin 2,
    Gate (13 : Fin 19) a b c d k →
    Selected 13 a.val c.val ((row65 13 a b c d).getD 4 0)
      ((row65 13 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell14 : ∀ a b c d k : Fin 2,
    Gate (14 : Fin 19) a b c d k →
    Selected 14 a.val c.val ((row65 14 a b c d).getD 4 0)
      ((row65 14 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell15 : ∀ a b c d k : Fin 2,
    Gate (15 : Fin 19) a b c d k →
    Selected 15 a.val c.val ((row65 15 a b c d).getD 4 0)
      ((row65 15 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell16 : ∀ a b c d k : Fin 2,
    Gate (16 : Fin 19) a b c d k →
    Selected 16 a.val c.val ((row65 16 a b c d).getD 4 0)
      ((row65 16 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell17 : ∀ a b c d k : Fin 2,
    Gate (17 : Fin 19) a b c d k →
    Selected 17 a.val c.val ((row65 17 a b c d).getD 4 0)
      ((row65 17 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

private theorem cell18 : ∀ a b c d k : Fin 2,
    Gate (18 : Fin 19) a b c d k →
    Selected 18 a.val c.val ((row65 18 a b c d).getD 4 0)
      ((row65 18 a b c d).getD 5 0) := by
  unfold Gate Selected
  decide +kernel

theorem certificate (y : Fin 19) (a b c d k : Fin 2)
    (gate : Gate y a b c d k) :
    Selected y.val a.val c.val ((row65 y a b c d).getD 4 0)
      ((row65 y a b c d).getD 5 0) := by
  have bound := y.isLt
  have choices : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases choices with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · have equal : y=(0 : Fin 19) := Fin.ext hy
    subst y
    exact cell0 a b c d k gate
  · have equal : y=(1 : Fin 19) := Fin.ext hy
    subst y
    exact cell1 a b c d k gate
  · have equal : y=(2 : Fin 19) := Fin.ext hy
    subst y
    exact cell2 a b c d k gate
  · have equal : y=(3 : Fin 19) := Fin.ext hy
    subst y
    exact cell3 a b c d k gate
  · have equal : y=(4 : Fin 19) := Fin.ext hy
    subst y
    exact cell4 a b c d k gate
  · have equal : y=(5 : Fin 19) := Fin.ext hy
    subst y
    exact cell5 a b c d k gate
  · have equal : y=(6 : Fin 19) := Fin.ext hy
    subst y
    exact cell6 a b c d k gate
  · have equal : y=(7 : Fin 19) := Fin.ext hy
    subst y
    exact cell7 a b c d k gate
  · have equal : y=(8 : Fin 19) := Fin.ext hy
    subst y
    exact cell8 a b c d k gate
  · have equal : y=(9 : Fin 19) := Fin.ext hy
    subst y
    exact cell9 a b c d k gate
  · have equal : y=(10 : Fin 19) := Fin.ext hy
    subst y
    exact cell10 a b c d k gate
  · have equal : y=(11 : Fin 19) := Fin.ext hy
    subst y
    exact cell11 a b c d k gate
  · have equal : y=(12 : Fin 19) := Fin.ext hy
    subst y
    exact cell12 a b c d k gate
  · have equal : y=(13 : Fin 19) := Fin.ext hy
    subst y
    exact cell13 a b c d k gate
  · have equal : y=(14 : Fin 19) := Fin.ext hy
    subst y
    exact cell14 a b c d k gate
  · have equal : y=(15 : Fin 19) := Fin.ext hy
    subst y
    exact cell15 a b c d k gate
  · have equal : y=(16 : Fin 19) := Fin.ext hy
    subst y
    exact cell16 a b c d k gate
  · have equal : y=(17 : Fin 19) := Fin.ext hy
    subst y
    exact cell17 a b c d k gate
  · have equal : y=(18 : Fin 19) := Fin.ext hy
    subst y
    exact cell18 a b c d k gate

#print axioms row65_literal
#print axioms certificate
end W20ScalarT240.Terminal61FourteenEightOneSeventh
