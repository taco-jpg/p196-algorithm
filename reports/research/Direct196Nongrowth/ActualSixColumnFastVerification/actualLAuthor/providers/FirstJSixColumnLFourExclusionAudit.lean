import P196.Direct196Nongrowth.FirstJSixColumnLFourExclusion
set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
example (t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ≠ [7,13,12,11,14,4] :=
  Direct196Nongrowth.FirstJSixColumnLFourExclusion.numeric196_after53_no_L_four
    t ht d L hd
#print axioms Direct196Nongrowth.FirstJSixColumnLFourExclusion.numeric196_after53_no_L_four
