import P196.Periodic.Rec0.SharpShield.Prefix
import P196.Periodic.Rec0.SharpShield.TraceData

/-! Kernel-checked reference-shield edges and guards at times 80 through 87.
The finite split keeps independent kernel replay within the per-module budget. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-- Exact two-inlet edges 80 through 87. -/
theorem edges10 : ∀ i : Fin 8,
    PrefixStep (row ⟨80 + i.val, by omega⟩)
      (row ⟨80 + i.val + 1, by omega⟩) := by
  unfold PrefixStep
  decide +kernel

theorem guards10 : ∀ i : Fin 8,
    (cap (phaseIter 0 (80 + i.val)) ++ tile (phaseIter 0 (80 + i.val))).IsPrefix
      (row ⟨80 + i.val, by omega⟩) := by
  decide +kernel

theorem bounds10 : ∀ i : Fin 8, ∀ v ∈ row ⟨80 + i.val, by omega⟩, v ≤ 18 := by
  decide +kernel

end P8SharpShield
