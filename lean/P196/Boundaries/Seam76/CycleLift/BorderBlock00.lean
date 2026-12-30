import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 0: geometry 0–23; shifts 0–19. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry00 : ∀ t : Fin 24, geometry (0 + t.val) := by
  decide +kernel

theorem shift00 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (0 + t.val) e.val := by
  decide +kernel

theorem target00 : ∀ t : Fin 20, target (0 + t.val) := by
  decide +kernel

#print axioms geometry00
#print axioms shift00
#print axioms target00
end N76CycleLift.BorderChecks
