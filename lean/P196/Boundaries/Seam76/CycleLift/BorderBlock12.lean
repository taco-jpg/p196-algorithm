import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 12: geometry 288–311; shifts 240–259. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry12 : ∀ t : Fin 24, geometry (288 + t.val) := by
  decide +kernel

theorem shift12 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (240 + t.val) e.val := by
  decide +kernel

theorem target12 : ∀ t : Fin 20, target (240 + t.val) := by
  decide +kernel

#print axioms geometry12
#print axioms shift12
#print axioms target12
end N76CycleLift.BorderChecks
