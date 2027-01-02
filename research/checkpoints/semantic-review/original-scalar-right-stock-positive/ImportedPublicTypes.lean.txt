import P196.OriginalMotifScalarRightStockPositive

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifScalarRightBirthSign

set_option autoImplicit false
set_option Elab.async false

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right)
    (hNonzero : centralDefect a ≠ 0)
    (hZero : frontStock q a.right = 0),
    e.rightAdded = 0 ∧ frontStock (18-q) b.right = 0 :=
  @P196.OriginalMotifScalarRightStockPositive.scalar_zero_right_stock_absorbs

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∀ j, j ≤ p →
      0 < frontStock ((f j).motif.getD 0 0) (f j).right :=
  @P196.OriginalMotifScalarRightStockPositive.returned_scalar_right_stock_pos

#print axioms P196.OriginalMotifScalarRightStockPositive.scalar_zero_right_stock_absorbs
#print axioms P196.OriginalMotifScalarRightStockPositive.returned_scalar_right_stock_pos
