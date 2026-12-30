import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 4: geometry 96–119; shifts 80–99. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry04 : ∀ t : Fin 24, geometry (96 + t.val) := by
  decide +kernel

theorem shift04 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (80 + t.val) e.val := by
  decide +kernel

theorem target04 : ∀ t : Fin 20, target (80 + t.val) := by
  decide +kernel

#print axioms geometry04
#print axioms shift04
#print axioms target04
end N76CycleLift.BorderChecks
