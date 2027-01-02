import P196.OriginalMotifScalarProductiveEscape

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarReturnedBirthSign
open P196.OriginalMotifScalarAliasLanguage

set_option autoImplicit false
set_option Elab.async false

example
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0) :
    ∃ j, ∃ hj : j < p, ∃ q,
      (q = 6 ∨ q = 12) ∧ (f j).motif = [q] ∧
      (e j hj).overflow = 1 ∧
      frontStock q (f j).right <
        (e j hj).rightAdded + frontStock (18-q) (f (j+1)).right ∧
      ((q = 6 ∧ 0 < centralDefect (f j)) ∨
       (q = 12 ∧ centralDefect (f j) < 0)) ∧
      ∃ R, (f j).right = motifPower [q] (frontStock q (f j).right) ++
        ((if q = 6 then 15 else 3) :: R) ∧
      ((∃ r : Nat, r ∈ R ∧ r ≠ q ∧
          r ≠ (if q = 6 then 15 else 3)) ∨
       ∃ c : Nat, (f j).center = some c ∧ c ≠ q) := by
  exact P196.OriginalMotifScalarProductiveEscape.returned_scalar_productive_escape
    p hp f e hreturn hinitial hNonzero

#print axioms P196.OriginalMotifScalarProductiveEscape.returned_scalar_productive_escape
