import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 9: geometry 216–239; shifts 180–199. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry09 : ∀ t : Fin 24, geometry (216 + t.val) := by
  decide +kernel

theorem shift09 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (180 + t.val) e.val := by
  decide +kernel

theorem target09 : ∀ t : Fin 20, target (180 + t.val) := by
  decide +kernel

#print axioms geometry09
#print axioms shift09
#print axioms target09
end N76CycleLift.BorderChecks
