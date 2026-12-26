import P196.Boundaries.UniformCaps.UniformCapAccounting.LeftData13

namespace N76UniformCapAccounting
open Agent2Exterior N76UniformCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem left13_rotation0_check : left13Check 0=true := by decide +kernel

theorem left13_rotation0_table (t : Fin 228) :
    leftPhaseResidue 13 0 t=left13Row 0 t := by
  exact (leftPhaseResidue_affine 0 t).trans (of_decide_eq_true
    (List.all_eq_true.mp left13_rotation0_check t (List.mem_range.mpr t.isLt)))

theorem returned_left13_rotation0_rows (Q : Nat → List Nat)
    (hW : ConstantCapWidth Q) (h : ReturningLeftCap 0 Q)
    (hw : (Q 0).length=13) (t : Fin 228) :
    alternatingSum (Q t)%11=left13Row 0 t := by
  have hh := returning_left_all_phase_charge 0 Q hW h t
  rw [hw] at hh
  exact hh.trans (left13_rotation0_table t)

theorem checked_left13_rotation0_rows (rows : List (List Nat))
    (hW : ConstantCapWidth (rowFn rows)) (h : leftRowsB 0 rows=true)
    (hw : (rowFn rows 0).length=13) (t : Fin 228) :
    alternatingSum (rowFn rows t)%11=left13Row 0 t := by
  exact returned_left13_rotation0_rows (rowFn rows) hW
    (returning_left_of_checked 0 rows h) hw t

#print axioms left13_rotation0_check
#print axioms left13_rotation0_table
#print axioms returned_left13_rotation0_rows
#print axioms checked_left13_rotation0_rows
end N76UniformCapAccounting
