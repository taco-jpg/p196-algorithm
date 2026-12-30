import P196.W20ScalarT240.Terminal36N12ZeroEighthTrees

namespace W20ScalarT240.Terminal36N12ZeroEighthJunction
open Terminal36N12ZeroEighthTrees
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem phase45Profile : ∀ d : Fin 6,
    (at45 d).all (fun q => decide (
      q.getD 4 0≤15 ∧
      (label d=7 → q.getD 4 0∈[6,7,8,14,15])))=true := by
  decide +kernel

#print axioms phase45Profile
end W20ScalarT240.Terminal36N12ZeroEighthJunction
