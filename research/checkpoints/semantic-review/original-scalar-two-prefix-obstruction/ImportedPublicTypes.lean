import P196.OriginalMotifScalarTwoPrefixObstruction

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue
open P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarTwoPrefixObstruction

example : ∀ (a : Frame),
    Prop :=
  @P196.OriginalMotifScalarTwoPrefixObstruction.ScalarTwoPrefix

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (hPrefix : ScalarTwoPrefix a)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower b.motif e.rightAdded ++ b.right)
    (hPositive : 0 < frontStock (b.motif.getD 0 0) b.right),
    e.overflow = 1 ∧ e.rightAdded = 0 ∧ ScalarTwoPrefix b :=
  @P196.OriginalMotifScalarTwoPrefixObstruction.scalar_two_prefix_step

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∀ j, j ≤ p → ¬ ScalarTwoPrefix (f j) :=
  @P196.OriginalMotifScalarTwoPrefixObstruction.returned_scalar_no_two_prefix

#print axioms P196.OriginalMotifScalarTwoPrefixObstruction.ScalarTwoPrefix
#print axioms P196.OriginalMotifScalarTwoPrefixObstruction.scalar_two_prefix_step
#print axioms P196.OriginalMotifScalarTwoPrefixObstruction.returned_scalar_no_two_prefix
