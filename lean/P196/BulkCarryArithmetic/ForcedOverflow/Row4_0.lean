import P196.BulkCarryArithmetic.ForcedOverflow.Check4

/-! Kernel-checked period-four certificate row with leading residue 0. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace PaperForcedOverflow

theorem row4_0_certificate : ∀ x : State3, Check4 (join4 ⟨0, by decide⟩ x) := by decide +kernel

theorem row4_0_census : census4Row ⟨0, by decide⟩ = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel

end PaperForcedOverflow
