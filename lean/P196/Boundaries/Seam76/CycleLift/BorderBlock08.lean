import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 8: geometry 192–215; shifts 160–179. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry08 : ∀ t : Fin 24, geometry (192 + t.val) := by
  decide +kernel

theorem shift08 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (160 + t.val) e.val := by
  decide +kernel

theorem target08 : ∀ t : Fin 20, target (160 + t.val) := by
  decide +kernel

#print axioms geometry08
#print axioms shift08
#print axioms target08
end N76CycleLift.BorderChecks
