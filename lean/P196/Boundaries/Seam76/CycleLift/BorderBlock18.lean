import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 18: geometry 432–455; shifts 360–379. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry18 : ∀ t : Fin 24, geometry (432 + t.val) := by
  decide +kernel

theorem shift18 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (360 + t.val) e.val := by
  decide +kernel

theorem target18 : ∀ t : Fin 20, target (360 + t.val) := by
  decide +kernel

#print axioms geometry18
#print axioms shift18
#print axioms target18
end N76CycleLift.BorderChecks
