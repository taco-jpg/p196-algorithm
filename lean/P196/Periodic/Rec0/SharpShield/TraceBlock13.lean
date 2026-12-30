import P196.Periodic.Rec0.SharpShield.Prefix
import P196.Periodic.Rec0.SharpShield.TraceData

/-! Kernel-checked reference-shield edges and guards at times 104 through 111.
The finite split keeps independent kernel replay within the per-module budget. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-- Exact two-inlet edges 104 through 111. -/
theorem edges13 : ∀ i : Fin 8,
    PrefixStep (row ⟨104 + i.val, by omega⟩)
      (row ⟨104 + i.val + 1, by omega⟩) := by
  unfold PrefixStep
  decide +kernel

theorem guards13 : ∀ i : Fin 8,
    (cap (phaseIter 0 (104 + i.val)) ++ tile (phaseIter 0 (104 + i.val))).IsPrefix
      (row ⟨104 + i.val, by omega⟩) := by
  decide +kernel

theorem bounds13 : ∀ i : Fin 8, ∀ v ∈ row ⟨104 + i.val, by omega⟩, v ≤ 18 := by
  decide +kernel

end P8SharpShield
