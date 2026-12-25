import P196.Direct196Nongrowth.Prefix17159AfterFive
open Lychrel196 DecimalDigits
open P196.Direct196Nongrowth.Prefix17159AfterFive
set_option autoImplicit false

example (n : Nat) (e f : Nat → Nat) (W N : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) f N)
    (hN : 4 ≤ N)
    (h0 : columnSum f N 0 = 1) (h1 : columnSum f N 1 = 7)
    (h2 : columnSum f N 2 = 15) (h3 : columnSum f N 3 = 9) :
    7 ≤ W ∧
      ((columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧
          columnSum e W 2 = 9 ∧ columnSum e W 3 = 0) ∨
       (columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧
          columnSum e W 2 = 18 ∧ columnSum e W 3 = 0) ∨
       (columnSum e W 0 = 10 ∧ columnSum e W 1 = 6 ∧
          columnSum e W 2 = 18 ∧ columnSum e W 3 = 9) ∨
       (columnSum e W 0 = 10 ∧ columnSum e W 1 = 15 ∧
          columnSum e W 2 = 18)) :=
  canonical_source_cases n e f W N hs ht hN h0 h1 h2 h3

example (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) :
    ¬ (4 ≤ L ∧ columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 9) :=
  numeric_after_five_no_prefix n t hn ht d L hd

example (t : Nat) (ht : t < 5) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    columnSum d L 0 ≠ 1 :=
  actual196_before_five_outer_ne_one t ht d L hd

example (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    ¬ (4 ≤ L ∧ columnSum d L 0 = 1 ∧ columnSum d L 1 = 7 ∧
      columnSum d L 2 = 15 ∧ columnSum d L 3 = 9) :=
  actual196_no_prefix t d L hd

#print axioms P196.Direct196Nongrowth.Prefix17159AfterFive.canonical_source_cases
#print axioms P196.Direct196Nongrowth.Prefix17159AfterFive.numeric_after_five_no_prefix
#print axioms P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one
#print axioms P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_no_prefix
