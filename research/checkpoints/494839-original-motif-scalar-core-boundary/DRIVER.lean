import P196.OriginalMotifScalarCoreBoundary
open DecimalDigits
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
set_option autoImplicit false
set_option Elab.async false

example :
  ∀ {a b c : Frame} (e : MotifEdge a b) (v : MotifEdge b c) (k : Nat),
    Lychrel196.step (V (a.word k)) = V (b.word (k+e.added)) ∧
    decimalLength (V (b.word (k+e.added))) =
      decimalLength (V (a.word k)) + v.overflow :=
  P196.OriginalMotifScalarCoreBoundary.consecutive_motif_numeric_step

#print axioms P196.OriginalMotifScalarCoreBoundary.consecutive_motif_numeric_step
