import P196.SpatialFourRigidity.Defs
namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Exhaustive phase0 check of the exact finite local relation. -/
theorem checked_edges_0 :
    ∀ z x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid (0 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (0 : Phase) s d.val,nextX (0 : Phase) s,b.val⟩
    Valid (next (0 : Phase)) u → RankEdge (0 : Phase) s u := by
  decide +kernel

#print axioms checked_edges_0
end SpatialFourRigidity

