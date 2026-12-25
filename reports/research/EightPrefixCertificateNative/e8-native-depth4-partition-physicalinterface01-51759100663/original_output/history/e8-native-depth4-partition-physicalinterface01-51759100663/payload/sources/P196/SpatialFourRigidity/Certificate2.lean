prelude
import P196.SpatialFourRigidity.Defs
namespace SpatialFourRigidity
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/- The finite quantifier is reduced using an actual consequence of Valid.
This follows the proof-size strategy of e8's independent phase6 repair,
issue481/8024438375. All phase2 arithmetic is proved here; no new premise
is added to the original public checked_edges_2 statement. -/
private theorem valid_x_2 (s : State) (h : Valid (2 : Phase) s) :
    s.x=7 ∨ s.x=16 := by
  rcases h with ⟨hz,hx,ha,hv⟩
  change (17+(s.x+(s.z+s.a)/10)/10)%10+(s.x+1)%10=15 at hv
  have hq : (s.z+s.a)/10 ≤ 1 := by omega
  by_cases hsmall : s.x ≤ 8
  · have hr : (s.x+(s.z+s.a)/10)/10 = 0 := Nat.div_eq_of_lt (by omega)
    have hm : (s.x+1)%10 = s.x+1 := Nat.mod_eq_of_lt (by omega)
    rw [hr,hm] at hv
    left
    omega
  · by_cases hnine : s.x=9
    · have hm : (s.x+1)%10 = 0 := by rw [hnine]
      rw [hm] at hv
      have hb : (17+(s.x+(s.z+s.a)/10)/10)%10 < 10 :=
        Nat.mod_lt _ (by decide)
      omega
    · have hr : (s.x+(s.z+s.a)/10)/10 = 1 := by omega
      have hm : (s.x+1)%10 = s.x-9 := by omega
      rw [hr,hm] at hv
      right
      omega

private theorem checked_edges_2_x7 :
    ∀ z : Fin 19, ∀ a : Fin 2, ∀ d : Fin 10, ∀ b : Fin 2,
    let s : State := ⟨z.val,7,a.val⟩
    let u : State := ⟨nextZ (2 : Phase) s d.val,nextX (2 : Phase) s,b.val⟩
    Valid (next (2 : Phase)) u → RankEdge (2 : Phase) s u := by
  decide +kernel

private theorem checked_edges_2_x16 :
    ∀ z : Fin 19, ∀ a : Fin 2, ∀ d : Fin 10, ∀ b : Fin 2,
    let s : State := ⟨z.val,16,a.val⟩
    let u : State := ⟨nextZ (2 : Phase) s d.val,nextX (2 : Phase) s,b.val⟩
    Valid (next (2 : Phase)) u → RankEdge (2 : Phase) s u := by
  decide +kernel

theorem checked_edges_2 :
    ∀ z x : Fin 19,
    ∀ a : Fin 2,
    let s : State := ⟨z.val,x.val,a.val⟩
    Valid (2 : Phase) s → ∀ d : Fin 10, ∀ b : Fin 2,
    let u : State := ⟨nextZ (2 : Phase) s d.val,nextX (2 : Phase) s,b.val⟩
    Valid (next (2 : Phase)) u → RankEdge (2 : Phase) s u := by
  intro z x a
  dsimp only
  intro hs d b
  rcases valid_x_2 ⟨z.val,x.val,a.val⟩ hs with hx|hx
  · change x.val=7 at hx
    simpa only [hx] using checked_edges_2_x7 z a d b
  · change x.val=16 at hx
    simpa only [hx] using checked_edges_2_x16 z a d b

#print axioms checked_edges_2
end SpatialFourRigidity
