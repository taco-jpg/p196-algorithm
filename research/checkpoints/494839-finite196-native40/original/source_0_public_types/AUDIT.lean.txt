import P196.OriginalMotifScalarCoreProjection
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifGeometricValue P196.OriginalMotifZeroDefectCommutation
open P196.OriginalMotifScalarCoreProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example : ∀ (a : Frame),
    Frame := @P196.OriginalMotifScalarCoreProjection.scalarCore

example : ∀ {a b : Frame}
    (e : MotifEdge a b) (q : Nat)
    (hq : q = 6 ∨ q = 12) (hm : a.motif = [q])
    (hleft : e.outLeft = b.left) (hbridge : e.bridge = []),
    ∃ v : MotifEdge (scalarCore a) (scalarCore b),
      v.overflow = e.overflow ∧ v.port = e.port ∧
      v.finish = e.port ∧ v.outLeft = e.outLeft ∧
      v.outMotif = e.outMotif ∧ v.outRight = [] ∧
      v.bridge = [] ∧ v.leftAdded = 0 ∧
      v.rightAdded = v.added ∧
      v.added = (if e.overflow = 0 then 0 else a.center.toList.length) ∧
      centralDefect (scalarCore a) = 0 := @P196.OriginalMotifScalarCoreProjection.scalar_core_edge

example : ∀ (p : Nat) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    ∃ (g : Nat → Frame)
      (v : ∀ j, j < p → MotifEdge (g j) (g (j+1))),
      g p = g 0 ∧ (∀ j, g j = scalarCore (f j)) ∧
      (∀ j (hj : j < p),
        (v j hj).overflow = (e j hj).overflow ∧
        (v j hj).port = (e j hj).port ∧
        (v j hj).finish = (e j hj).port ∧
        (v j hj).outLeft = (e j hj).outLeft ∧
        (v j hj).outMotif = (e j hj).outMotif ∧
        (v j hj).outRight = [] ∧
        (v j hj).bridge = [] ∧
        (v j hj).leftAdded = 0 ∧
        (v j hj).rightAdded = (v j hj).added ∧
        (v j hj).added =
          (if (e j hj).overflow = 0 then 0
            else (f j).center.toList.length) ∧
        centralDefect (g j) = 0) := @P196.OriginalMotifScalarCoreProjection.returned_scalar_core_projection

#print axioms P196.OriginalMotifScalarCoreProjection.scalarCore
#print axioms P196.OriginalMotifScalarCoreProjection.scalar_core_edge
#print axioms P196.OriginalMotifScalarCoreProjection.returned_scalar_core_projection
