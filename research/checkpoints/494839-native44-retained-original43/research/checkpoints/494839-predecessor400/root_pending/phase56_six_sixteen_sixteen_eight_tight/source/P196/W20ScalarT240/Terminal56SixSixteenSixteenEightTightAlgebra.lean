import P196.W20ScalarT240.Terminal56SixSixteenSixteenEightSixAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenEightTight
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row61 (x : Fin 9) : List Nat := [7,6,8,14,6,0,x.val]
def row62 (x : Fin 9) (a : Fin 2) : List Nat := (step 61 (row61 x) a.val).take 7
def row63 (x : Fin 9) (a b : Fin 2) : List Nat :=
  (step 62 (row62 x a) b.val).take 7
def row64 (x : Fin 9) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 x a b) c.val).take 7
def row65 (x : Fin 9) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 x a b c) d.val).take 6
def row66 (x : Fin 9) (a b c d e : Fin 2) : List Nat :=
  (step 65 (row65 x a b c d) e.val).take 6

theorem seventh61_four : ∀ (x : Fin 9) (a b c : Fin 2),
    ((row63 x a b).getD 6 0+c.val)/10=1 →
    x.val=4 ∧ a.val=1 ∧
      row62 x a=[15,12,17,8,13,0,9] ∧
      row63 x a b=[7,9,11,16,12,4,9+b.val] := by
  decide +kernel

theorem sixth65_small : ∀ (x : Fin 9) (a b c d e : Fin 2),
    ((row63 x a b).getD 6 0+c.val)/10=1 →
    (row65 x a b c d).getD 5 0∈[0,1,2] ∧
      ((row65 x a b c d).getD 5 0+e.val)/10=0 := by
  decide +kernel

#print axioms seventh61_four
#print axioms sixth65_small
end W20ScalarT240.Terminal56SixSixteenSixteenEightTight
