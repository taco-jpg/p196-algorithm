import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73SeventeenEighteenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (j : Fin 2) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,17+j.val,w.val] a.val).take 4
def row75 (j : Fin 2) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 j w a) b.val).take 4
def row76 (j : Fin 2) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 75 (row75 j w a b) c.val).take 4
def row77 (j : Fin 2) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 j w a b c) d.val).take 3
def row78 (j : Fin 2) (w : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 77 (row77 j w a b c d) e.val).take 3
def row79 (j : Fin 2) (w : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 j w a b c d e) f.val).take 3
def row80 (j : Fin 2) (w : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 j w a b c d e f) g.val).take 3

def Gate (j : Fin 2) (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  ((row75 j w a b).getD 2 0+((row75 j w a b).getD 3 0+c.val)/10)/10=1 ∧
  (row78 j w a b c d e).getD 0 0=7 ∧
  ((row80 j w a b c d e f g).take 2=[17,3] ∨
    (row80 j w a b c d e f g).take 2=[17,12]) ∧
  (row80 j w a b c d e f g).getD 2 0∈[1,6,10,15]

private theorem cell0 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (0 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell1 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (1 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell2 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (2 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell3 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (3 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell4 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (4 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell5 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (5 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell6 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (6 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell7 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (7 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell8 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (8 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell9 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (9 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell10 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (10 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell11 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (11 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell12 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (12 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell13 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (13 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell14 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (14 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell15 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (15 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell16 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (16 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell17 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (17 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell18 : ∀ j a b c d e f g : Fin 2,
    ¬ Gate j (18 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

theorem certificate (j : Fin 2) (w : Fin 19) (a b c d e f g : Fin 2) :
    ¬ Gate j w a b c d e f g := by
  have bound := w.isLt
  have choices : w.val=0 ∨ w.val=1 ∨ w.val=2 ∨ w.val=3 ∨ w.val=4 ∨ w.val=5 ∨ w.val=6 ∨ w.val=7 ∨ w.val=8 ∨ w.val=9 ∨ w.val=10 ∨ w.val=11 ∨ w.val=12 ∨ w.val=13 ∨ w.val=14 ∨ w.val=15 ∨ w.val=16 ∨ w.val=17 ∨ w.val=18 := by omega
  rcases choices with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
  · have equal : w=(0 : Fin 19) := Fin.ext hw
    subst w
    exact cell0 j a b c d e f g
  · have equal : w=(1 : Fin 19) := Fin.ext hw
    subst w
    exact cell1 j a b c d e f g
  · have equal : w=(2 : Fin 19) := Fin.ext hw
    subst w
    exact cell2 j a b c d e f g
  · have equal : w=(3 : Fin 19) := Fin.ext hw
    subst w
    exact cell3 j a b c d e f g
  · have equal : w=(4 : Fin 19) := Fin.ext hw
    subst w
    exact cell4 j a b c d e f g
  · have equal : w=(5 : Fin 19) := Fin.ext hw
    subst w
    exact cell5 j a b c d e f g
  · have equal : w=(6 : Fin 19) := Fin.ext hw
    subst w
    exact cell6 j a b c d e f g
  · have equal : w=(7 : Fin 19) := Fin.ext hw
    subst w
    exact cell7 j a b c d e f g
  · have equal : w=(8 : Fin 19) := Fin.ext hw
    subst w
    exact cell8 j a b c d e f g
  · have equal : w=(9 : Fin 19) := Fin.ext hw
    subst w
    exact cell9 j a b c d e f g
  · have equal : w=(10 : Fin 19) := Fin.ext hw
    subst w
    exact cell10 j a b c d e f g
  · have equal : w=(11 : Fin 19) := Fin.ext hw
    subst w
    exact cell11 j a b c d e f g
  · have equal : w=(12 : Fin 19) := Fin.ext hw
    subst w
    exact cell12 j a b c d e f g
  · have equal : w=(13 : Fin 19) := Fin.ext hw
    subst w
    exact cell13 j a b c d e f g
  · have equal : w=(14 : Fin 19) := Fin.ext hw
    subst w
    exact cell14 j a b c d e f g
  · have equal : w=(15 : Fin 19) := Fin.ext hw
    subst w
    exact cell15 j a b c d e f g
  · have equal : w=(16 : Fin 19) := Fin.ext hw
    subst w
    exact cell16 j a b c d e f g
  · have equal : w=(17 : Fin 19) := Fin.ext hw
    subst w
    exact cell17 j a b c d e f g
  · have equal : w=(18 : Fin 19) := Fin.ext hw
    subst w
    exact cell18 j a b c d e f g

#print axioms certificate
end W20ScalarT240.Terminal73SeventeenEighteenClosed
