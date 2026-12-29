import Marker
import W20Spatial.Code

/-! A vertical signature for the full rec0 computation. The spatial
cuts advance after phases zero and four of each epoch. This moves the
deletion through three net tile gains with no stored coefficient buffer. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def offset (j : Nat) := 2 * ((j+9)%10)
def place (j i : Nat) := 20 + offset j + (i+3)/4

theorem place_step (j i : Nat) : place j (i+1) = place j i + moveAt i := by
  unfold place moveAt
  split <;> omega

theorem place_end (j : Nat) :
    place j 8 = 20*(1+gain j) + offset (j+1) := by
  unfold place gain offset
  split <;> omega

theorem cycle_length {F : Nat → List Nat} (hf : InnerCycle F)
    (j : Nat) (hj : j ≤ 30) : (F j).length = (F 1).length + 2*offset j := by
  have he := chain_length (one_lifts 8 (by decide) _ _ (cycle_chain hf))
    (by decide) j hj
  unfold offset
  omega

theorem run_length (C : List Nat) (i : Nat) :
    (run C i).length = C.length + 40 + (i+1)/2 := by
  induction i with
  | zero => rw [run,frame_length]
  | succ i ih =>
    rw [run,inside,length_pairs,List.length_append,norm_length,
      P8ReturnReachability.marker_phaseIter_zero_length,ih]
    split <;> omega

def record (i p : Nat) (X : List Nat) : W20Spatial.Port :=
  let c := lowCarry (phaseIter 0 i)
  ⟨entering c X p, entering c X (X.length-p), lag i (norm 10 X c).1 p⟩

def profile (F : Nat → List Nat) (u : Nat) : W20Spatial.Profile := fun t =>
  let j := t.val / 8
  let i := t.val % 8
  record i (place j i + u) (run (F j) i)

theorem record_valid (t i p : Nat) (ht : i = t%8) {X : List Nat} (hx : Bounded X) :
    W20Spatial.Valid t (record i p X) := by
  let c := lowCarry (phaseIter 0 i)
  have hcarry (k : Nat) : entering c X k ≤ 1 :=
    norm_carry_le_one 10 (by decide) _ _
      (fun x h => hx x (List.mem_of_mem_take h)) (finite_phase_identities _).1
  have hd (k : Nat) : digitAt (norm 10 X c).1 k ≤ 9 := by
    unfold digitAt
    cases hk : (norm 10 X c).1[k]? with
    | none => simp
    | some x =>
      have hx' := norm_digit_lt 10 (by decide) X c x (List.mem_of_getElem? hk)
      simp only [Option.getD_some]
      omega
  refine ⟨hcarry _,hcarry _,?_,?_⟩
  · change lag i (norm 10 X c).1 p ≤ 9
    unfold lag
    split
    · split <;> exact hd _
    · decide
  · intro he
    have hi : i%2 ≠ 0 := by unfold W20ScalarT240.clock at he; split at he <;> omega
    change lag i (norm 10 X c).1 p = 0
    exact if_neg hi

theorem profile_good {F : Nat → List Nat} (hf : InnerCycle F) (u : Nat) :
    W20Spatial.Good (profile F u) := by
  intro t
  have h := (cycle_bounds hf (t.val / 8) (by omega)).1
  exact record_valid _ _ _ rfl (run_aligned h (t.val%8) (by omega)).2.1

theorem same_port {F : Nat → List Nat} {u v : Nat}
    (he : profile F u = profile F v) (j i : Nat) (hj : j < 30) (hi : i < 8) :
    record i (place j i + u) (run (F j) i) =
      record i (place j i + v) (run (F j) i) := by
  have h := congrFun he ⟨8*j+i,by omega⟩
  simp only [profile,show (8*j+i)/8 = j by omega,show (8*j+i)%8 = i by omega] at h
  exact h

def smaller (F : Nat → List Nat) (u v j : Nat) : List Nat :=
  shave (offset j+u) (offset j+v) (F j)

theorem shorten_steps {F : Nat → List Nat} (hf : InnerCycle F)
    {u v : Nat} (hu : u < v) (hv : 2*v+2 ≤ (F 1).length)
    (he : profile F u = profile F v) (j i : Nat) (hj : j < 30) (hi : i ≤ 8) :
    run (smaller F u v j) i = shave (place j i+u) (place j i+v) (run (F j) i) := by
  have hlen := cycle_length hf j (by omega)
  induction i with
  | zero =>
    rw [run,run]
    have ha : place j 0+u = 20*1+(offset j+u) := by unfold place;omega
    have hb : place j 0+v = 20*1+(offset j+v) := by unfold place;omega
    rw [ha,hb,shave_frame 1 (by omega) (by omega)]
    rfl
  | succ i ih =>
    have hs := same_port he j i hj hi
    simp only [record,W20Spatial.Port.mk.injEq] at hs
    have hb : 2*(place j i+v) < (run (F j) i).length := by
      rw [run_length]
      unfold place
      omega
    rw [run,ih (by omega),run,place_step,
      show place j i + moveAt i + u = place j i + u + moveAt i by omega,
      show place j i + moveAt i + v = place j i + v + moveAt i by omega]
    exact inside_shave i (by unfold place;omega) (by omega) hb hs.1 hs.2.1 hs.2.2

theorem shorten_cycle {F : Nat → List Nat} (hf : InnerCycle F)
    {u v : Nat} (hu : u < v) (hv : 2*v+2 ≤ (F 1).length)
    (he : profile F u = profile F v) :
    InnerCycle (smaller F u v) ∧
      (smaller F u v 1).length + 2*(v-u) = (F 1).length := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold smaller
    rw [hf.1]
    rfl
  · intro j hj
    have hlen := cycle_length hf (j+1) hj
    rw [shorten_steps hf hu hv he j 8 hj (by decide),hf.2 j hj,place_end,
      Nat.add_assoc,Nat.add_assoc,shave_frame _ (by omega) (by omega)]
    rfl
  · have h1 : offset 1 = 0 := by decide
    rw [smaller,h1,Nat.zero_add,Nat.zero_add,shave_length (by omega) (by omega)]
    omega

end Rec0Rotation
