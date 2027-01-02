import P196.OriginalMotifScalarPureRightObstruction
open Agent107.FoldedTransducer
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifGeometricValue P196.OriginalMotifScalarRightBirthSign
open P196.OriginalMotifScalarPureRightObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (q : Nat) (hq : q = 6 ∨ q = 12) (hMotif : a.motif = [q])
    (hGrowth : e.overflow = 1)
    (hLayout : e.outRight ++ (terminalExtra e.finish a.center).toList =
      motifPower [18-q] e.rightAdded ++ b.right)
    (hPure : ∀ r : Nat, r ∈ b.right → r = 18-q),
    centralDefect b = 0 := scalar_pure_right_target_growth_zero

example : ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (hNonzero : centralDefect (f 0) ≠ 0),
    ∀ j, j ≤ p →
      frontStock ((f j).motif.getD 0 0) (f j).right < (f j).right.length := returned_scalar_right_has_residual

#print axioms P196.OriginalMotifScalarPureRightObstruction.scalar_pure_right_target_growth_zero
#print axioms P196.OriginalMotifScalarPureRightObstruction.returned_scalar_right_has_residual
