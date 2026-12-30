import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 3: geometry 72–95; shifts 60–79. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry03 : ∀ t : Fin 24, geometry (72 + t.val) := by
  decide +kernel

theorem shift03 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (60 + t.val) e.val := by
  decide +kernel

theorem target03 : ∀ t : Fin 20, target (60 + t.val) := by
  decide +kernel

#print axioms geometry03
#print axioms shift03
#print axioms target03
end N76CycleLift.BorderChecks
