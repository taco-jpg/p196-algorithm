import P196.Direct196Nongrowth.Actual196NineColumnImageExclusion

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 t) d L) (hL : 9 ≤ L) :
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7,columnSum d L 8] ≠ [10,5,12,11,4,9,13,5,0] :=
  @P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded t d L hc hL

#print axioms P196.Direct196Nongrowth.Actual196NineColumnImageExclusion.actual196_nine_prefix_excluded
