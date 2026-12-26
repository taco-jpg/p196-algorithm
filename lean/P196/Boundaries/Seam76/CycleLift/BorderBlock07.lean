import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 7: geometry 168–191; shifts 140–159. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry07 : ∀ t : Fin 24, geometry (168 + t.val) := by
  decide +kernel

theorem shift07 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (140 + t.val) e.val := by
  decide +kernel

theorem target07 : ∀ t : Fin 20, target (140 + t.val) := by
  decide +kernel

#print axioms geometry07
#print axioms shift07
#print axioms target07
end N76CycleLift.BorderChecks
