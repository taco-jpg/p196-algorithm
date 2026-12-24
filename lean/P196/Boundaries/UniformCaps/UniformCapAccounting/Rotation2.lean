import P196.Boundaries.UniformCaps.UniformCapAccounting.Data13
import P196.Boundaries.UniformCaps.UniformCapAccounting.Affine

namespace N76UniformCapAccounting
open Agent2Exterior
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem right13_rotation2_affine_check :
    (List.range 228).all (fun t => decide
      (affineRightResidue 2 t=right13Row 2 t))=true := by decide +kernel

theorem right13_rotation2_check : right13Check 2=true := by
  unfold right13Check
  apply List.all_eq_true.mpr
  intro t ht
  simp only [decide_eq_true_eq]
  exact (rightPhaseResidue_affine 2 t).trans
    (of_decide_eq_true (List.all_eq_true.mp right13_rotation2_affine_check t ht))

theorem right13_rotation2_table (t : Fin 228) :
    rightPhaseResidue 13 2 t=right13Row 2 t := by
  exact of_decide_eq_true (List.all_eq_true.mp right13_rotation2_check t
    (List.mem_range.mpr t.isLt))

theorem returned_right13_rotation2_rows (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap 2 Q)
    (hw : (Q 0).length=13) (t : Fin 228) :
    alternatingSum (Q t)%11=right13Row 2 t := by
  have hh := returning_right_all_phase_charge 2 Q hW h t
  rw [hw] at hh
  exact hh.trans (right13_rotation2_table t)

#print axioms right13_rotation2_check
#print axioms right13_rotation2_table
#print axioms returned_right13_rotation2_rows
end N76UniformCapAccounting
