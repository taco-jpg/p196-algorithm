import Bound

/-! A finite search over half-centres. The Boolean procedure is an
existence criterion. No evaluation at the full bound is claimed. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def seek : Nat → (List Nat → Bool) → Bool
  | 0, P => P []
  | k+1, P => P [] || (List.range 19).any (fun a => seek k (fun X => P (a :: X)))

theorem seek_iff (k : Nat) (P : List Nat → Bool) :
    seek k P = true ↔ ∃ X, X.length ≤ k ∧ Bounded X ∧ P X = true := by
  induction k generalizing P with
  | zero =>
    rw [seek]
    constructor
    · intro h
      exact ⟨[],by decide,by simp [Bounded],h⟩
    · rintro ⟨X,hx,_,hp⟩
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hx)] at hp
      exact hp
  | succ k ih =>
    rw [seek,Bool.or_eq_true,List.any_eq_true]
    constructor
    · rintro (h | ⟨a,ha,hh⟩)
      · exact ⟨[],Nat.zero_le _,by simp [Bounded],h⟩
      rw [List.mem_range] at ha
      obtain ⟨X,hx,hb,hp⟩ := (ih _).mp hh
      refine ⟨a :: X,by rw [List.length_cons]; omega,?_,hp⟩
      intro v hv
      rcases List.mem_cons.mp hv with he | hv
      · omega
      · exact hb v hv
    · rintro ⟨X,hx,hb,hp⟩
      cases X with
      | nil => exact Or.inl hp
      | cons a X =>
        have ha := hb a List.mem_cons_self
        rw [List.length_cons] at hx
        exact Or.inr ⟨a,List.mem_range.mpr (by omega),(ih _).mpr
          ⟨X,by omega,fun v hv => hb v (List.mem_cons_of_mem a hv),hp⟩⟩

def halfTest (X : List Nat) : Bool :=
  trial (X ++ X.reverse) ||
    (List.range 19).any (fun a => trial (X ++ [a] ++ X.reverse))

theorem halfTest_sound {X : List Nat} (h : halfTest X = true) :
    ∃ C, C.length ≤ 2*X.length+1 ∧ trial C = true := by
  rw [halfTest,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with h | ⟨a,_,h⟩
  · exact ⟨_,by rw [List.length_append,List.length_reverse]; omega,h⟩
  · exact ⟨_,by simp only [List.length_append,List.length_reverse,List.length_singleton]; omega,h⟩

theorem halfTest_complete {C : List Nat} (ht : trial C = true) :
    halfTest (C.take (C.length/2)) = true := by
  let k := C.length / 2
  change halfTest (C.take k) = true
  have h := trial_restrictions ht
  have hk : C.drop (C.length-k) = (C.take k).reverse := by
    rw [List.reverse_take,h.2.1]
  have he := List.take_append_drop (C.length-k) C
  rw [hk] at he
  rw [halfTest,Bool.or_eq_true,List.any_eq_true]
  by_cases heven : C.length-k = k
  · rw [heven] at he
    exact Or.inl (by rw [he]; exact ht)
  · have hl : k < C.length := by unfold k at *; omega
    have hb := h.1 C[k] (List.getElem_mem hl)
    rw [show C.length-k = k+1 by unfold k at *; omega,
      List.take_succ_eq_append_getElem hl] at he
    exact Or.inr ⟨C[k],List.mem_range.mpr (by omega),by rw [he]; exact ht⟩

theorem seek_half_iff (k : Nat) :
    seek k halfTest = true ↔ ∃ C, C.length ≤ 2*k+1 ∧ trial C = true := by
  rw [seek_iff]
  constructor
  · rintro ⟨X,hx,_,ht⟩
    obtain ⟨C,hl,hc⟩ := halfTest_sound ht
    exact ⟨C,by omega,hc⟩
  · rintro ⟨C,hc,ht⟩
    have hb := (trial_restrictions ht).1
    exact ⟨C.take (C.length/2),by rw [List.length_take]; omega,
      fun v hv => hb v (List.mem_of_mem_take hv),halfTest_complete ht⟩

theorem finite_trial_iff :
    (∃ D, wordIter 240 (template 0 240 D) = template 0 243 D) ↔
    seek W20Spatial.capacity halfTest = true := by
  rw [t240_bounded_iff,seek_half_iff]
  rfl

end Rec0Rotation
