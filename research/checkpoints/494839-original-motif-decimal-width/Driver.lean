import P196.OriginalMotifDecimalWidth

open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)

set_option autoImplicit false
set_option Elab.async false

example : ∀ (L : Nat) (q : Nat → Nat), Admissible L q →
    decimalLength (value q L) = nextWidth q L :=
  P196.OriginalMotifDecimalWidth.admissible_value_decimalLength

example : ∀ {a b : Frame} (e : MotifEdge a b) (k : Nat),
    decimalLength (V (a.word k)) = width (a.word k) + e.overflow :=
  P196.OriginalMotifDecimalWidth.motif_edge_value_decimalLength

#print axioms P196.OriginalMotifDecimalWidth.admissible_value_decimalLength
#print axioms P196.OriginalMotifDecimalWidth.motif_edge_value_decimalLength
