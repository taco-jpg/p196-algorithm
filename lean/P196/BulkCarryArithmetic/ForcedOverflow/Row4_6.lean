import P196.BulkCarryArithmetic.ForcedOverflow.Check4

/-! Kernel-checked period-four certificate row with leading residue 6. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace PaperForcedOverflow

theorem row4_6_certificate : ∀ x : State3, Check4 (join4 ⟨6, by decide⟩ x) := by decide +kernel

theorem row4_6_census : census4Row ⟨6, by decide⟩ = [13, 0, 6, 6, 1, 1, 0, 12, 1, 12, 0, 0, 0, 0] := by decide +kernel

end PaperForcedOverflow
