import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 10: geometry 240–263; shifts 200–219. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry10 : ∀ t : Fin 24, geometry (240 + t.val) := by
  decide +kernel

theorem shift10 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (200 + t.val) e.val := by
  decide +kernel

theorem target10 : ∀ t : Fin 20, target (200 + t.val) := by
  decide +kernel

#print axioms geometry10
#print axioms shift10
#print axioms target10
end N76CycleLift.BorderChecks
