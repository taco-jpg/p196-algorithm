import Cell

/-! Adjacent profiles reproduce every actual spatial column in the
shortest centre. This includes the clock wrap from time 239 to zero. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

theorem digitAt_frame (k : Nat) {C : List Nat} {p : Nat} (hp : p < C.length) :
    digitAt (frame k C) (20*k+p) = digitAt C p := by
  have hl : (rp (tile 0) k).length = 20*k := by
    rw [length_rp,(phase_bounds (0 : Fin 8)).2.1]
  rw [frame,digitAt_append (by rw [List.length_append,hl];omega),digitAt,
    List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left]
  rfl

theorem run_reverse {C : List Nat} (hs : C.reverse = C) (i : Nat) :
    (run C i).reverse = run C i := by
  cases i with
  | zero =>
    simp only [run,frame,List.reverse_append,reverse_rp,List.reverse_reverse,
      List.append_assoc,hs]
  | succ i => exact pairs_reverse _

def spatialColumn (F : Nat → List Nat) (u : Nat) : W20Spatial.Column := fun t =>
  let j := t.val / 8
  let i := t.val % 8
  digitAt (run (F j) i) (place j i + u)

theorem seam_at {F : Nat → List Nat} (hf : InnerCycle F)
    {u : Nat} (hu : u < (F 1).length) (j : Nat) (hj : j < 30) :
    digitAt (run (F j) 8) (place j 8 + u) =
      digitAt (run (F (j+1)) 0) (place (j+1) 0 + u) := by
  have hl := cycle_length hf (j+1) hj
  have hp : offset (j+1) + u < (F (j+1)).length := by omega
  have he : place (j+1) 0 + u = 20*1+(offset (j+1)+u) := by unfold place; omega
  rw [hf.2 j hj,place_end,Nat.add_assoc,digitAt_frame _ hp,
    run,he,digitAt_frame 1 hp]

theorem next_spatial {F : Nat → List Nat} (hf : InnerCycle F)
    {u : Nat} (hu : u < (F 1).length) (t : W20Spatial.Time) :
    spatialColumn F u (W20Spatial.tick t) =
      digitAt (run (F (t.val/8)) (t.val%8+1))
        (place (t.val/8) (t.val%8+1)+u) := by
  simp only [spatialColumn,W20Spatial.tick]
  by_cases he : t.val = 239
  · rw [he]
    change digitAt (run (F 0) 0) (place 0 0+u) = digitAt (run (F 29) 8) (place 29 8+u)
    rw [seam_at hf hu 29 (by decide),show (29:Nat)+1 = 30 by decide,hf.1,
      show place 30 0 = place 0 0 by decide]
  rw [Nat.mod_eq_of_lt (show t.val+1 < 240 by omega)]
  by_cases hi : t.val % 8 = 7
  · rw [show (t.val+1)/8 = t.val/8+1 by omega,show (t.val+1)%8 = 0 by omega,
      hi,show (7:Nat)+1 = 8 by decide,seam_at hf hu _ (by omega)]
  · rw [show (t.val+1)/8 = t.val/8 by omega,show (t.val+1)%8 = t.val%8+1 by omega]

theorem profile_link {F : Nat → List Nat} (hf : InnerCycle F)
    {u : Nat} (hu : u < (F 1).length) :
    W20Spatial.Link (profile F u) (spatialColumn F u) (profile F (u+1)) := by
  intro t
  rw [next_spatial hf hu t,place_step,
    show place (t.val/8) (t.val%8) + moveAt (t.val%8) + u =
      place (t.val/8) (t.val%8) + u + moveAt (t.val%8) by omega]
  let j := t.val / 8
  let i := t.val % 8
  have hj : j ≤ 30 := by unfold j;omega
  have hi : i ≤ 8 := by unfold i;omega
  have hc := cycle_bounds hf j hj
  have hb := (run_aligned hc.1 i hi).2.1
  have hs := run_reverse hc.2 i
  have hp : place j i+u+1 < (run (F j) i).length := by
    rw [run_length,cycle_length hf j hj]
    unfold place
    omega
  exact column_step t.val i (place j i+u) rfl hb hs (by unfold place; omega) hp

theorem profile_decodes {F : Nat → List Nat} (hf : InnerCycle F)
    {u : Nat} (hu : u < (F 1).length) :
    W20Spatial.adjacentB (profile F u) (profile F (u+1)) = true ∧
    W20Spatial.rebuild (profile F u) (profile F (u+1)) = spatialColumn F u :=
  (W20Spatial.labelled_iff _ _ _).mp (profile_link hf hu)

def readback (n : Nat) (P : Nat → W20Spatial.Profile) : List Nat :=
  List.ofFn (fun u : Fin n => W20Spatial.rebuild (P u.val) (P (u.val+1)) ⟨8,by decide⟩)

theorem readback_exact {F : Nat → List Nat} (hf : InnerCycle F) :
    readback (F 1).length (profile F) = F 1 := by
  unfold readback
  apply List.ext_getElem (by rw [List.length_ofFn])
  intro u hL hu
  rw [List.getElem_ofFn]
  change W20Spatial.rebuild (profile F u) (profile F (u+1)) ⟨8,by decide⟩ = (F 1)[u]
  rw [(profile_decodes hf hu).2]
  change digitAt (frame 1 (F 1)) (20*1+u) = (F 1)[u]
  rw [digitAt_frame 1 hu,digitAt_at hu]

end Rec0Rotation
