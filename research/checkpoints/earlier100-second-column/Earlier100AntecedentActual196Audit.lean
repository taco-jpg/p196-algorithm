import P196.Direct196Nongrowth.Earlier100AntecedentActual196
open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.Earlier100AntecedentActual196
set_option autoImplicit false
set_option Elab.async false
example (t L : Nat) (d : Nat → Nat) (ht : 4 ≤ t)
    (hd : Canonical (orbit 196 t) d L) :
    ¬ (3 ≤ L ∧ columnSum d L 0 = 14 ∧
      columnSum d L 1 = 8 ∧ columnSum d L 2 = 9) :=
  actual196_after_four_no_prefix_fourteen_eight_nine t L d ht hd
#print axioms actual196_after_four_no_prefix_fourteen_eight_nine
