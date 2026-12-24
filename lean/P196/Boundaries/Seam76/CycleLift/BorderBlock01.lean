import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 1: geometry 24–47; shifts 20–39. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry01 : ∀ t : Fin 24, geometry (24 + t.val) := by
  decide +kernel

theorem shift01 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (20 + t.val) e.val := by
  decide +kernel

theorem target01 : ∀ t : Fin 20, target (20 + t.val) := by
  decide +kernel

#print axioms geometry01
#print axioms shift01
#print axioms target01
end N76CycleLift.BorderChecks
