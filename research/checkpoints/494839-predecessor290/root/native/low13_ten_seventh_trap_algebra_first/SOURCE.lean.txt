import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal17TenSeventhTrap
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (y : Nat) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6,8,11,10,y] a.val).take 7
def row19 (y : Nat) (a b : Fin 2) : List Nat :=
  (step 18 (row18 y a) b.val).take 7
def row20 (y : Nat) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 y a b) c.val).take 7
def row21 (y : Nat) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 y a b c) d.val).take 6

private theorem three_trace : ∀ a b c d : Fin 2,
    ((row19 3 a b).getD 6 0+c.val)/10=1 →
    c.val=1 ∧
    row19 3 a b=[6,7,9,11,11,4,9] ∧
    row20 3 a b c=[12,15,9,3,3,10,9] ∧
    row21 3 a b c d=[9,5,13,6,4,d.val] := by
  decide +kernel

private theorem eight_zero_trace : ∀ a b c d : Fin 2,
    a.val=0 →
    ((row19 8 a b).getD 6 0+c.val)/10=1 →
    c.val=1 ∧
    row19 8 a b=[6,7,9,11,11,4,9] ∧
    row20 8 a b c=[12,15,9,3,3,10,9] ∧
    row21 8 a b c d=[9,5,13,6,4,d.val] := by
  decide +kernel

/-- These two source cases have the same actual middle rows once the
row19 cut6 recurrence is imposed. The row20 cut7 remains independent. -/
theorem source_trace (y : Nat) (a b c d : Fin 2)
    (selected : y=3 ∨ (y=8 ∧ a.val=0))
    (gate19 : ((row19 y a b).getD 6 0+c.val)/10=1) :
    c.val=1 ∧
    row19 y a b=[6,7,9,11,11,4,9] ∧
    row20 y a b c=[12,15,9,3,3,10,9] ∧
    row21 y a b c d=[9,5,13,6,4,d.val] := by
  rcases selected with rfl | ⟨rfl,azero⟩
  · exact three_trace a b c d gate19
  · exact eight_zero_trace a b c d azero gate19

def row22 (d e : Fin 2) : List Nat :=
  (step 21 [9,5,13,6,4,d.val] e.val).take 6
def row23 (d e f : Fin 2) : List Nat :=
  (step 22 (row22 d e) f.val).take 6
def row24 (d e f g : Fin 2) : List Nat :=
  (step 23 (row23 d e f) g.val).take 6
def row25 (d e f g h : Fin 2) : List Nat :=
  (step 24 (row24 d e f g) h.val).take 5

private theorem tail_checked : ∀ d e f g h : Fin 2,
    ((row23 d e f).getD 5 0+g.val)/10=1 →
    9≤(row25 d e f g h).getD 4 0 →
    d.val=1 ∧ e.val=1 := by
  decide +kernel

/-- The row23 cut5 and row25 cut4 lower bound select both earlier bits.
The row22, row23, and row24 omitted suffixes remain separate. -/
theorem tail_forces_ones (d e f g h : Fin 2)
    (gate23 : ((row23 d e f).getD 5 0+g.val)/10=1)
    (gate25 : 9≤(row25 d e f g h).getD 4 0) :
    d.val=1 ∧ e.val=1 :=
  tail_checked d e f g h gate23 gate25

#print axioms source_trace
#print axioms tail_forces_ones
end W20ScalarT240.Terminal17TenSeventhTrap
