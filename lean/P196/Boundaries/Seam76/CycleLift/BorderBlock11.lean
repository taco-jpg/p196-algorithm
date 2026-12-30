import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 11: geometry 264–287; shifts 220–239. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry11 : ∀ t : Fin 24, geometry (264 + t.val) := by
  decide +kernel

theorem shift11 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (220 + t.val) e.val := by
  decide +kernel

theorem target11 : ∀ t : Fin 20, target (220 + t.val) := by
  decide +kernel

#print axioms geometry11
#print axioms shift11
#print axioms target11
end N76CycleLift.BorderChecks
