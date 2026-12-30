import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal73ThirteenSelectedClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row74 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 73 [11,12,13,w.val] a.val).take 4
def row75 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 74 (row74 w a) b.val).take 4
def row76 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 75 (row75 w a b) c.val).take 4
def row77 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 76 (row76 w a b c) d.val).take 3
def row78 (w : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 77 (row77 w a b c d) e.val).take 3
def row79 (w : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 78 (row78 w a b c d e) f.val).take 3
def row80 (w : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 79 (row79 w a b c d e f) g.val).take 3


def Gate (w : Fin 19) (a b c d e f g : Fin 2) : Prop :=
  ((row75 w a b).getD 2 0+((row75 w a b).getD 3 0+c.val)/10)/10=1 ∧
  ((row80 w a b c d e f g).take 2=[17,3] ∨
    (row80 w a b c d e f g).take 2=[17,12]) ∧
  (row80 w a b c d e f g).getD 2 0∈[1,6,10,15]

private theorem cell6 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (6 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell7 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (7 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell8 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (8 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell9 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (9 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell10 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (10 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell11 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (11 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell12 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (12 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell13 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (13 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

private theorem cell14 : ∀ a b c d e f g : Fin 2,
    ¬ Gate (14 : Fin 19) a b c d e f g := by
  unfold Gate
  decide +kernel

theorem selected_excluded (w : Fin 19) (a b c d e f g : Fin 2)
    (selected : w.val∈[6,7,8,9,10,11,12,13,14]) : ¬ Gate w a b c d e f g := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at selected
  rcases selected with h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · have eq : w=(6 : Fin 19) := Fin.ext h6
    subst w
    exact cell6 a b c d e f g
  · have eq : w=(7 : Fin 19) := Fin.ext h7
    subst w
    exact cell7 a b c d e f g
  · have eq : w=(8 : Fin 19) := Fin.ext h8
    subst w
    exact cell8 a b c d e f g
  · have eq : w=(9 : Fin 19) := Fin.ext h9
    subst w
    exact cell9 a b c d e f g
  · have eq : w=(10 : Fin 19) := Fin.ext h10
    subst w
    exact cell10 a b c d e f g
  · have eq : w=(11 : Fin 19) := Fin.ext h11
    subst w
    exact cell11 a b c d e f g
  · have eq : w=(12 : Fin 19) := Fin.ext h12
    subst w
    exact cell12 a b c d e f g
  · have eq : w=(13 : Fin 19) := Fin.ext h13
    subst w
    exact cell13 a b c d e f g
  · have eq : w=(14 : Fin 19) := Fin.ext h14
    subst w
    exact cell14 a b c d e f g

#print axioms selected_excluded
end W20ScalarT240.Terminal73ThirteenSelectedClosed
