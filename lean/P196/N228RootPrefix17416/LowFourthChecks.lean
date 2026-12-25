import P196.N228RootPrefix17415.Engine

namespace N228RootPrefix17416
open N228RootPrefix17415
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- All five low fourth coefficients exhaust in the unchanged sound
opening engine. These exact finite computations are checked by the kernel. -/
theorem low_fourth_exhausted :
    ∀ w : Fin 5,
      layers [[17,4,16,w.val]] (if w.val=0 then 12 else 10) = [] := by
  decide +kernel

#print axioms low_fourth_exhausted
end N228RootPrefix17416
