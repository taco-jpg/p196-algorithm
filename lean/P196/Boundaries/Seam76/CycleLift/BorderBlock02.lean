import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 2: geometry 48–71; shifts 40–59. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry02 : ∀ t : Fin 24, geometry (48 + t.val) := by
  decide +kernel

theorem shift02 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (40 + t.val) e.val := by
  decide +kernel

theorem target02 : ∀ t : Fin 20, target (40 + t.val) := by
  decide +kernel

#print axioms geometry02
#print axioms shift02
#print axioms target02
end N76CycleLift.BorderChecks
