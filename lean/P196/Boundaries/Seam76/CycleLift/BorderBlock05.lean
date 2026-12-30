import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 5: geometry 120–143; shifts 100–119. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry05 : ∀ t : Fin 24, geometry (120 + t.val) := by
  decide +kernel

theorem shift05 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (100 + t.val) e.val := by
  decide +kernel

theorem target05 : ∀ t : Fin 20, target (100 + t.val) := by
  decide +kernel

#print axioms geometry05
#print axioms shift05
#print axioms target05
end N76CycleLift.BorderChecks
