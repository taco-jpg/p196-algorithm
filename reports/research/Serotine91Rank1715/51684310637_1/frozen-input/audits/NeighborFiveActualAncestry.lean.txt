import P196.Direct196Nongrowth.NeighborFiveActualAncestry
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (n t : Nat) (_hn : 0 < n) (_ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (_hd : Canonical (orbit n t) d L)
    (_hL : 5 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15),
    ¬ ((columnSum d L 3 = 10 ∧
          1 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 5) ∨
       (columnSum d L 3 = 11 ∧
          9 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 11)) :=
  P196.Direct196Nongrowth.NeighborFiveActualAncestry.numeric_after_six_no_closed_five_prefix

example : ∀
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L) (_hL : 5 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15),
    ¬ ((columnSum d L 3 = 10 ∧
          1 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 5) ∨
       (columnSum d L 3 = 11 ∧
          9 ≤ columnSum d L 4 ∧ columnSum d L 4 ≤ 11)) :=
  P196.Direct196Nongrowth.NeighborFiveActualAncestry.actual196_no_closed_five_prefix

#print axioms P196.Direct196Nongrowth.NeighborFiveActualAncestry.numeric_after_six_no_closed_five_prefix
#print axioms P196.Direct196Nongrowth.NeighborFiveActualAncestry.actual196_no_closed_five_prefix
