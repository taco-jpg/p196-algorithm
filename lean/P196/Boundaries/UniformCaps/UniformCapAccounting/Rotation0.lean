import P196.Boundaries.UniformCaps.UniformCapAccounting.Data13

namespace N76UniformCapAccounting
open Agent2Exterior
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem right13_rotation0_check : right13Check 0=true := by decide +kernel

theorem right13_rotation0_table (t : Fin 228) :
    rightPhaseResidue 13 0 t=right13Row 0 t := by
  exact of_decide_eq_true (List.all_eq_true.mp right13_rotation0_check t
    (List.mem_range.mpr t.isLt))

theorem returned_right13_rotation0_rows (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningRightCap 0 Q)
    (hw : (Q 0).length=13) (t : Fin 228) :
    alternatingSum (Q t)%11=right13Row 0 t := by
  have hh := returning_right_all_phase_charge 0 Q hW h t
  rw [hw] at hh
  exact hh.trans (right13_rotation0_table t)

#print axioms right13_rotation0_check
#print axioms right13_rotation0_table
#print axioms returned_right13_rotation0_rows
end N76UniformCapAccounting
