import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 17: geometry 408–431; shifts 340–359. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry17 : ∀ t : Fin 24, geometry (408 + t.val) := by
  decide +kernel

theorem shift17 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (340 + t.val) e.val := by
  decide +kernel

theorem target17 : ∀ t : Fin 20, target (340 + t.val) := by
  decide +kernel

#print axioms geometry17
#print axioms shift17
#print axioms target17
end N76CycleLift.BorderChecks
