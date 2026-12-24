import P196.N228SpatialEightB.PrefixCertificates.Physical
import P196.N228SpatialEightB.PrefixCertificates.Cut1Rows

/-! Bind the literal cut-one descriptors to every original physical phase.
The source collar, actual low inlet, synthetic high-left pad and complete
target collar are checked together. Cap-word rows are not identified. -/
namespace N228SpatialEightB.PrefixCertificates

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem cut1_actual_data :
    (List.range 228).all
      (fun t => decide (Cut1Rows.rowAt t=actualRow t 1))=true := by
  decide +kernel

/-- Every cached descriptor is the exact projected row at its original
time, including the complete target collar at the closing phase227. -/
theorem cut1_rows_actual (t : Nat) (ht : t<228) :
    Cut1Rows.rowAt t=actualRow t 1 :=
  of_decide_eq_true
    (List.all_eq_true.mp cut1_actual_data t (List.mem_range.mpr ht))

/-- A verified calculation on a literal descriptor applies to the same
physical row. Its independent prefix-membership hypotheses are unchanged. -/
theorem cut1_rowCheckB_actual (t k M : Nat) (S T : Labels) (ht : t<228)
    (h : rowCheckB (Cut1Rows.rowAt t) k M S T=true) :
    rowCheckB (actualRow t 1) k M S T=true := by
  rw [← cut1_rows_actual t ht]
  exact h

#print axioms cut1_rows_actual
#print axioms cut1_rowCheckB_actual
end N228SpatialEightB.PrefixCertificates
