import P196.Boundaries.Seam76.CycleLift.BorderChecks

/-! Fixed-border finite block 16: geometry 384–407; shifts 320–339. -/
namespace N76CycleLift.BorderChecks
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem geometry16 : ∀ t : Fin 24, geometry (384 + t.val) := by
  decide +kernel

theorem shift16 : ∀ t : Fin 20, ∀ e : Fin 2,
    shift (320 + t.val) e.val := by
  decide +kernel

theorem target16 : ∀ t : Fin 20, target (320 + t.val) := by
  decide +kernel

#print axioms geometry16
#print axioms shift16
#print axioms target16
end N76CycleLift.BorderChecks
