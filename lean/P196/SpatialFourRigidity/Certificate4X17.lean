prelude
import P196.SpatialFourRigidity.Defs
namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem checked_edges_4_x17 :
    ∀ z : Fin 19, ∀ a : Fin 2,
    let s : State := ⟨z.val,17,a.val⟩
    Valid (4 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (4 : Phase) s d.val,nextX (4 : Phase) s,b.val⟩
    Valid (next (4 : Phase)) u → RankEdge (4 : Phase) s u := by
  decide +kernel

#print axioms checked_edges_4_x17
end SpatialFourRigidity
