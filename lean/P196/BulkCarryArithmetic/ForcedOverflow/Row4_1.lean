import P196.BulkCarryArithmetic.ForcedOverflow.Check4

/-! Kernel-checked period-four certificate row with leading residue 1. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace PaperForcedOverflow

theorem row4_1_certificate : ∀ x : State3, Check4 (join4 ⟨1, by decide⟩ x) := by decide +kernel

theorem row4_1_census : census4Row ⟨1, by decide⟩ = [21, 9, 6, 6, 0, 0, 1, 20, 1, 20, 0, 1, 6, 6] := by decide +kernel

end PaperForcedOverflow
