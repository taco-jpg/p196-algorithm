import P196.Direct196Nongrowth.Original24FromCurrentPrefix

set_option autoImplicit false
set_option Elab.async false
open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface

example
    (tau L r : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 tau) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0, columnSum d L 1, columnSum d L 2,
      columnSum d L 3, columnSum d L 4] = [1,7,15,11,r]) :
    ∃ q : Original24Inputs tau, q.d = d ∧ q.L = L ∧ q.r = r := by
  exact P196.Direct196Nongrowth.Original24FromCurrentPrefix.original24_inputs_of_current_prefix
    tau L r d hd hL hr0 hr1 hcurrent

#print axioms P196.Direct196Nongrowth.Original24FromCurrentPrefix.original24_inputs_of_current_prefix
