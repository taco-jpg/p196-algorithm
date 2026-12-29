import Ports
import W20Spatial.Collision

/-! A finite bound for arbitrary centres in a complete rec0 T240
return. The bound is independent of any scalar periodicity premise. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 250000

def limit : Nat := 2*W20Spatial.capacity+1

theorem repeated_value (n : Nat) (f : Nat → Nat) (hf : ∀ u, f u < n) :
    ∃ u v : Nat, u < v ∧ v ≤ n ∧ f u = f v := by
  let g : Fin (n+1) → Fin n := fun i => ⟨f i.val,hf i.val⟩
  obtain ⟨i,j,hij,he⟩ := W20Spatial.fin_collision n g
  have hv : f i.val = f j.val := congrArg (fun k : Fin n => k.val) he
  exact ⟨i.val,j.val,hij,Nat.le_of_lt_succ j.isLt,hv⟩

theorem collision {F : Nat → List Nat} (hf : InnerCycle F) :
    ∃ u v : Nat, u < v ∧ v ≤ W20Spatial.capacity ∧ profile F u = profile F v := by
  have h := repeated_value W20Spatial.capacity (fun i => W20Spatial.code (profile F i))
    (fun i => W20Spatial.code_lt (profile F i) (profile_good hf i))
  obtain ⟨u,v,hu,hv,he⟩ := h
  exact ⟨u,v,hu,hv,W20Spatial.code_inj (profile F u) (profile F v)
    (profile_good hf u) (profile_good hf v) he⟩

theorem trial_shorten {C : List Nat} (ht : trial C = true) (hl : limit < C.length) :
    ∃ D, trial D = true ∧ D.length < C.length ∧ D.length % 2 = C.length % 2 := by
  have hf := trial_sound ht
  obtain ⟨u,v,hu,hv,he⟩ := collision hf
  unfold limit at hl
  have h : 2*v+2 ≤ (recovered C 1).length := by change 2*v+2 ≤ C.length; omega
  obtain ⟨hg,hs⟩ := shorten_cycle hf hu h he
  change (smaller (recovered C) u v 1).length + 2*(v-u) = C.length at hs
  exact ⟨_,trial_complete hg,by omega,by omega⟩

theorem trial_bounded_aux (n : Nat) (C : List Nat)
    (hn : C.length = n) (ht : trial C = true) :
    ∃ D, trial D = true ∧ D.length ≤ limit ∧ D.length ≤ C.length ∧
      D.length % 2 = C.length % 2 := by
  induction n using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases h : C.length ≤ limit
    · exact ⟨C,ht,h,Nat.le_refl _,rfl⟩
    obtain ⟨D,hd,hs,hp⟩ := trial_shorten ht (by omega)
    obtain ⟨E,he,hl,hle,hep⟩ := ih D.length (by omega) D rfl hd
    exact ⟨E,he,hl,by omega,hep.trans hp⟩

theorem trial_bounded {C : List Nat} (ht : trial C = true) :
    ∃ D, trial D = true ∧ D.length ≤ limit ∧ D.length ≤ C.length ∧
      D.length % 2 = C.length % 2 :=
  trial_bounded_aux _ C rfl ht

theorem t240_bounded_iff :
    (∃ D, wordIter 240 (template 0 240 D) = template 0 243 D) ↔
    ∃ C, C.length ≤ limit ∧ trial C = true := by
  rw [t240_trial_iff]
  constructor
  · rintro ⟨C,ht⟩
    obtain ⟨D,hd,hl,_⟩ := trial_bounded ht
    exact ⟨D,hl,hd⟩
  · rintro ⟨C,_,ht⟩
    exact ⟨C,ht⟩

end Rec0Rotation
