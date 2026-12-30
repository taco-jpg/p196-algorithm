import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightTightAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightSixtyNine
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row65 (z : Fin 3) : List Nat := [5,13,8,10,6,z.val]
def row66 (z : Fin 3) (a : Fin 2) : List Nat :=
  (step 65 (row65 z) a.val).take 6
def row67 (z : Fin 3) (a b : Fin 2) : List Nat :=
  (step 66 (row66 z a) b.val).take 6
def row68 (z : Fin 3) (a b c : Fin 2) : List Nat :=
  (step 67 (row67 z a b) c.val).take 6
def row69 (z : Fin 3) (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 z a b c) d.val).take 5
def cut67five (z : Fin 3) (a b c : Fin 2) : Nat :=
  ((row67 z a b).getD 5 0+c.val)/10
def cut68five (z : Fin 3) (a b c d : Fin 2) : Nat :=
  ((row68 z a b c).getD 5 0+d.val)/10

def Pair69 (v w : Nat) : Prop :=
  (v=0 ∧ w∈[1,2,3,4,5,6,7,8]) ∨
  (v=1 ∧ w∈[0,1])

theorem small_transport : ∀ (z : Fin 3) (a b c d : Fin 2),
    ((row67 z a b).getD 4 0+cut67five z a b c)/10=0 →
    ((row68 z a b c).getD 4 0+cut68five z a b c d)/10=1 →
    row69 z a b c d≠[12,10,1,0,0] →
    row69 z a b c d≠[12,10,1,0,9] →
    (row69 z a b c d).take 3=[12,10,1] ∧
    Pair69 ((row69 z a b c d).getD 3 0) ((row69 z a b c d).getD 4 0) ∧
    (z.val=0 → a.val=1) ∧
    ((row69 z a b c d).getD 3 0=1 → z.val=2 ∧ a.val=1 ∧ c.val=1) := by
  unfold Pair69
  decide +kernel

theorem zero67_selects_zero69 : ∀ (z : Fin 3) (a b c d : Fin 2),
    cut67five z a b c=0 →
    ((row68 z a b c).getD 4 0+cut68five z a b c d)/10=1 →
    (row69 z a b c d).getD 3 0=0 := by
  decide +kernel

#print axioms small_transport
#print axioms zero67_selects_zero69
end W20ScalarT240.Terminal56SixSixteenSixteenEightSixtyNine
