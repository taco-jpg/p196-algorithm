import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 13: geometry 312–335; shifts 260–279. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry13 : ∀ t : Fin 24, geometry (312 + t.val) := by
  decide +kernel

theorem shift13 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (260 + t.val) e.val := by
  decide +kernel

theorem target13 : ∀ t : Fin 20, target (260 + t.val) := by
  decide +kernel

#print axioms geometry13
#print axioms shift13
#print axioms target13
end N76CycleLift.BorderChecks
