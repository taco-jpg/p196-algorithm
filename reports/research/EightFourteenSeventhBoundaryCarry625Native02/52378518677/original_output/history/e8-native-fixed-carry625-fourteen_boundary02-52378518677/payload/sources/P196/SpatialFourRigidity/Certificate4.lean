prelude
import P196.SpatialFourRigidity.Defs
import P196.SpatialFourRigidity.ArithmeticProbe
import P196.SpatialFourRigidity.Certificate4X8
import P196.SpatialFourRigidity.Certificate4X17
namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Reuse the exact strict-compiled and officially replayed arithmetic lemma. -/
private theorem valid_phase4_x (s : State) (hs : Valid (4 : Phase) s) :
    s.x=8 ∨ s.x=17 := by
  rcases hs with ⟨hz,hx,ha,he⟩
  change (11+(s.x+(s.z+s.a)/10)/10)%10+(s.x+1)%10=10 at he
  exact SpatialFourRigidityProbe.phase4_classification s.z s.x s.a hz hx ha he

theorem checked_edges_4 :
    ∀ z x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid (4 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (4 : Phase) s d.val,nextX (4 : Phase) s,b.val⟩
    Valid (next (4 : Phase)) u → RankEdge (4 : Phase) s u := by
  intro z x a
  dsimp only
  intro hs d b
  rcases valid_phase4_x ⟨z.val,x.val,a.val⟩ hs with hx|hx
  · change x.val = 8 at hx
    simpa only [hx] using checked_edges_4_x8 z a (by simpa only [hx] using hs) d b
  · change x.val = 17 at hx
    simpa only [hx] using checked_edges_4_x17 z a (by simpa only [hx] using hs) d b

#print axioms checked_edges_4
end SpatialFourRigidity
