import P196.OriginalMotifScalarMinimumStockNormalization

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign

set_option autoImplicit false
set_option Elab.async false

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∃ (d : Nat) (F : Nat → Frame)
      (E : ∀ j, j < p → MotifEdge (F j) (F (j+1))),
      F p = F 0 ∧
      (∀ j, F j =
        (⟨(f j).left, (f j).motif, (f j).right.drop d, (f j).center⟩ : Frame)) ∧
      (∀ j (hj : j < p),
        (E j hj).overflow = (e j hj).overflow ∧
        (E j hj).port = (e j hj).port ∧
        (E j hj).finish = (e j hj).finish ∧
        (E j hj).outLeft = (e j hj).outLeft ∧
        (E j hj).outMotif = (e j hj).outMotif ∧
        (E j hj).bridge = (e j hj).bridge ∧
        (E j hj).added = (e j hj).added ∧
        (E j hj).leftAdded = (e j hj).leftAdded ∧
        (E j hj).rightAdded = (e j hj).rightAdded ∧
        (e j hj).outRight =
          motifPower (f (j+1)).motif d ++ (E j hj).outRight) ∧
      centralDefect (F 0) ≠ 0 ∧
      (∀ j, j ≤ p →
        frontStock ((f j).motif.getD 0 0) (f j).right =
          d + frontStock ((F j).motif.getD 0 0) (F j).right ∧
        1 ≤ frontStock ((F j).motif.getD 0 0) (F j).right ∧
        (f j).right.length = d + (F j).right.length ∧
        ∀ k : Nat, (f j).word k = (F j).word (k+d)) ∧
      ∃ r : Nat, r < p ∧
        frontStock ((F r).motif.getD 0 0) (F r).right = 1 :=
  @P196.OriginalMotifScalarMinimumStockNormalization.returned_scalar_minimum_stock_one

#print axioms P196.OriginalMotifScalarMinimumStockNormalization.returned_scalar_minimum_stock_one
