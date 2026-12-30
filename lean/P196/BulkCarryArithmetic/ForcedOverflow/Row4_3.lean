import P196.BulkCarryArithmetic.ForcedOverflow.Check4

/-! Kernel-checked period-four certificate row with leading residue 3. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace PaperForcedOverflow

theorem row4_3_certificate : ∀ x : State3, Check4 (join4 ⟨3, by decide⟩ x) := by decide +kernel

theorem row4_3_census : census4Row ⟨3, by decide⟩ = [13, 0, 6, 6, 1, 1, 0, 12, 1, 12, 1, 0, 0, 0] := by decide +kernel

end PaperForcedOverflow
