import P196.Periodic.Rec0.SharpShield.Prefix
import P196.Periodic.Rec0.SharpShield.TraceData

/-! Kernel-checked reference-shield edges and guards at times 152 through 159.
The finite split keeps independent kernel replay within the per-module budget. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-- Exact two-inlet edges 152 through 159. -/
theorem edges19 : ∀ i : Fin 8,
    PrefixStep (row ⟨152 + i.val, by omega⟩)
      (row ⟨152 + i.val + 1, by omega⟩) := by
  unfold PrefixStep
  decide +kernel

theorem guards19 : ∀ i : Fin 8,
    (cap (phaseIter 0 (152 + i.val)) ++ tile (phaseIter 0 (152 + i.val))).IsPrefix
      (row ⟨152 + i.val, by omega⟩) := by
  decide +kernel

theorem bounds19 : ∀ i : Fin 8, ∀ v ∈ row ⟨152 + i.val, by omega⟩, v ≤ 18 := by
  decide +kernel

end P8SharpShield
