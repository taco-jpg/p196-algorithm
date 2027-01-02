import P196.OriginalMotifScalarMinimumStockReset

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∃ m : Nat, 0 < m ∧
      (∀ i, i ≤ p →
        m ≤ frontStock ((f i).motif.getD 0 0) (f i).right) ∧
      ∃ j : Nat, ∃ hj : j < p, ∃ q : Nat, ∃ u : State, ∃ Y : List Nat,
        (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
        frontStock q (f j).right = m ∧ (e j hj).overflow = 1 ∧
        (f j).right = motifPower [q] m ++ (f j).right.drop m ∧
        (e j hj).outRight = motifPower [18-q] m ++ Y ∧
        PairPath (e j hj).port (motifPower [q] m)
          (motifPower [18-q] m) u ∧
        PairPath u ((f j).right.drop m) Y (e j hj).finish ∧
        u.high ≠ (e j hj).port.high :=
  @P196.OriginalMotifScalarMinimumStockReset.returned_scalar_minimum_stock_nonreset

#print axioms P196.OriginalMotifScalarMinimumStockReset.returned_scalar_minimum_stock_nonreset
