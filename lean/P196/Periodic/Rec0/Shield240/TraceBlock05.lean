import P196.Periodic.Rec0.SharpShield.Prefix
import P196.Periodic.Rec0.Shield240.TraceData

namespace P8SharpShield240
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

theorem edges05 : ∀ i : Fin 8,
    P8SharpShield.PrefixStep
      (row ⟨40 + i.val, by omega⟩)
      (row ⟨40 + i.val + 1, by omega⟩) := by
  unfold P8SharpShield.PrefixStep
  decide +kernel

theorem guards05 : ∀ i : Fin 8,
    (cap (phaseIter 0 (40 + i.val)) ++
      tile (phaseIter 0 (40 + i.val))).IsPrefix
        (row ⟨40 + i.val, by omega⟩) := by
  decide +kernel

end P8SharpShield240
