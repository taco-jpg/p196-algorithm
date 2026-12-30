import P196.Boundaries.UniformCaps.UniformCapAccounting.Parity
import P196.Boundaries.UniformCaps.UniformCapAccounting.Rotation0
import P196.Boundaries.UniformCaps.UniformCapAccounting.Rotation1
import P196.Boundaries.UniformCaps.UniformCapAccounting.Rotation2
import P196.Boundaries.UniformCaps.UniformCapAccounting.Rotation3
import P196.Boundaries.UniformCaps.UniformCapAccounting.Rotation4
import P196.Boundaries.UniformCaps.UniformCapAccounting.Rotation5

namespace N76UniformCapAccounting
open Agent2Exterior N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem right13_table : ∀ r : Fin 6, ∀ t : Fin 228,
    rightPhaseResidue 13 r t=right13Row r t := by
  intro r t
  have hr : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4 ∨ r.val=5 := by
    have hb := r.isLt
    omega
  rcases hr with hr | hr | hr | hr | hr | hr
  · simpa only [hr] using right13_rotation0_table t
  · simpa only [hr] using right13_rotation1_table t
  · simpa only [hr] using right13_rotation2_table t
  · simpa only [hr] using right13_rotation3_table t
  · simpa only [hr] using right13_rotation4_table t
  · simpa only [hr] using right13_rotation5_table t

theorem returned_right13_rows (r : Fin 6) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap r Q)
    (hw : (Q 0).length=13) (t : Fin 228) :
    alternatingSum (Q t)%11=right13Row r t := by
  have hh := returning_right_all_phase_charge r Q hW h t
  rw [hw] at hh
  exact hh.trans (right13_table r t)

theorem checked_right13_rows (r : Fin 6) (rows : List (List Nat))
    (hW : ConstantCapWidth (rowFn rows)) (h : rightRowsB r rows=true)
    (hw : (rowFn rows 0).length=13) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=right13Row r t := by
  exact returned_right13_rows r (rowFn rows) hW
    (returning_right_of_checked r rows h) hw t

theorem returned_odd_right_rows (r : Fin 6) (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap r Q)
    (hw : (Q 0).length%2=1) (t : Fin 228) :
    alternatingSum (Q t)%11=right13Row r t := by
  have hh := returning_right_all_phase_charge r Q hW h t
  have hp := rightPhaseResidue_same_parity (Q 0).length 13 r t hw
  exact hh.trans (hp.trans (right13_table r t))

theorem checked_odd_right_rows (r : Fin 6) (rows : List (List Nat))
    (hW : ConstantCapWidth (rowFn rows)) (h : rightRowsB r rows=true)
    (hw : (rowFn rows 0).length%2=1) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=right13Row r t := by
  exact returned_odd_right_rows r (rowFn rows) hW
    (returning_right_of_checked r rows h) hw t

#print axioms right13_table
#print axioms returned_right13_rows
#print axioms checked_right13_rows
#print axioms returned_odd_right_rows
#print axioms checked_odd_right_rows
end N76UniformCapAccounting
