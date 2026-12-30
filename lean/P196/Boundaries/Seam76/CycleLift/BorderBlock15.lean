import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 15: geometry 360–383; shifts 300–319. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry15 : ∀ t : Fin 24, geometry (360 + t.val) := by
  decide +kernel

theorem shift15 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (300 + t.val) e.val := by
  decide +kernel

theorem target15 : ∀ t : Fin 20, target (300 + t.val) := by
  decide +kernel

#print axioms geometry15
#print axioms shift15
#print axioms target15
end N76CycleLift.BorderChecks
