import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 14: geometry 336–359; shifts 280–299. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry14 : ∀ t : Fin 24, geometry (336 + t.val) := by
  decide +kernel

theorem shift14 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (280 + t.val) e.val := by
  decide +kernel

theorem target14 : ∀ t : Fin 20, target (280 + t.val) := by
  decide +kernel

#print axioms geometry14
#print axioms shift14
#print axioms target14
end N76CycleLift.BorderChecks
