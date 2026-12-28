import P196.SpatialFourRigidity.Defs
namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- At this odd phase the farther-left high digit does not enter either
successor coefficient. The finite certificate therefore checks its single
representative0; the public theorem retains every actual digit0..9. -/
private theorem checked_edges_1_data :
    ∀ z x : Fin 19, ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid (1 : Phase) s → ∀ b : Fin 2,
    let u : State := ⟨nextZ (1 : Phase) s 0,nextX (1 : Phase) s,b.val⟩
    Valid (next (1 : Phase)) u → RankEdge (1 : Phase) s u := by
  decide +kernel

theorem checked_edges_1 :
    ∀ z x : Fin 19, ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid (1 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (1 : Phase) s d.val,nextX (1 : Phase) s,b.val⟩
    Valid (next (1 : Phase)) u → RankEdge (1 : Phase) s u := by
  intro z x a
  dsimp only
  intro hs d b
  exact checked_edges_1_data z x a hs b

#print axioms checked_edges_1
end SpatialFourRigidity
