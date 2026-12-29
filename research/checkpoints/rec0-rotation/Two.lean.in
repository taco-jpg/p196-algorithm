import Schedule

/-! A two-tile guard for a short rec0 epoch. No bound on the central
length, midpoint parity, or symmetry is needed for the guard. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def front (i : Nat) : List Nat :=
  let t := phaseIter 0 i
  cap t ++ tile t ++ (tile t).take (20 - 2 * i)

theorem front_edges : ∀ i : Fin 8,
    P8SharpShield.PrefixStep (front i.val) (front (i.val + 1)) := by
  unfold P8SharpShield.PrefixStep
  decide +kernel

theorem two_frames {C : List Nat} (hb : Bounded C) (i : Nat) (hi : i ≤ 8) :
    ∃ E, Bounded E ∧ wordIter i (template 0 2 C) =
      P8SharpShield.frame (front i) E := by
  induction i with
  | zero =>
    have h0 : front 0 = cap 0 ++ rp (tile 0) 2 := by decide +kernel
    refine ⟨C,hb,?_⟩
    rw [h0]
    simp only [wordIter, template, P8SharpShield.frame, List.reverse_append,
      reverse_rp, List.append_assoc]
  | succ i ih =>
    obtain ⟨D,hd,he⟩ := ih (by omega)
    rw [wordIter, he]
    exact P8SharpShield.prefixStep_sound _ _ D (front_edges ⟨i,hi⟩) hd

theorem two_shield : P8SharpShield.RawShield 2 8 := by
  intro C hb q hq i hi
  have hq' : template 0 q C = template 0 2 (frame (q - 2) C) := by
    have he := template_add_core 0 2 (q - 2) C
    rw [show 2 + (q - 2) = q by omega] at he
    exact he
  obtain ⟨D,_,hd⟩ := two_frames (frame_bounded (q - 2) hb) i hi
  let t := phaseIter 0 i
  have hs : (cap t ++ tile t).IsPrefix (front i) :=
    ⟨(tile t).take (20 - 2 * i),rfl⟩
  obtain ⟨E,he⟩ := P8SharpShield.frame_shrink _ _ D hs
  have hw : wordIter i (template 0 q C) = P8SharpShield.frame (cap t ++ tile t) E := by
    rw [hq',hd,he]
  have hb' : Bounded (template 0 q C) := by
    have hinner := frame_bounded q hb
    intro x hx
    have ht : template 0 q C = cap 0 ++ frame q C ++ (cap 0).reverse := by
      simp only [template, frame, List.append_assoc]
    rw [ht] at hx
    simp only [List.mem_append, List.mem_reverse] at hx
    rcases hx with (h | h) | h
    · exact cap_bounded 0 _ h
    · exact hinner _ h
    · exact cap_bounded 0 _ h
  have hb'' : Bounded (wordIter i (template 0 q C)) := by
    cases i with
    | zero => exact hb'
    | succ i => exact P8SharpShield.wordStep_bounded _
  refine ⟨E,P8SharpShield.frame_inner_bound _ _ (hw ▸ hb''),?_⟩
  simpa only [P8SharpShield.frame, template, rp_succ, rp_zero,
    List.append_nil, List.reverse_append, List.append_assoc, t] using hw

/-- This version permits an arbitrary target centre and gain. -/
theorem edge_two_iff {C : List Nat} (h : Bounded C)
    (q : Nat) (hq : 2 ≤ q) (e : Nat) (D : List Nat) :
    wordIter 8 (template 0 q C) = template 0 (q + e) D ↔
    wordIter 8 (template 0 2 C) = template 0 (2 + e) D := by
  obtain ⟨X,_,hbase,hall⟩ := P8SharpShield.finite_lift 2 8 two_shield C h
    2 (by decide) 8 (by decide)
  rw [phaseIter_period 0 8 (by decide)] at hbase hall
  have hwide := hall (q - 2)
  rw [show 2 + (q - 2) = q by omega] at hwide
  rw [hwide,hbase]
  have hh := P8SharpShield.template_add_iff 0 1 (2 + e) (q - 2) X D
  rwa [show 1 + (q - 2) = q - 2 + 1 by omega,
    show 2 + e + (q - 2) = q + e by omega] at hh

theorem chain_two_iff {F : Nat → List Nat} {N : Nat} (q : Nat) (hq : 2 ≤ q) :
    Chain q N F ↔ Chain 2 N F := by
  constructor
  · rintro ⟨ht,hb,he⟩
    exact ⟨ht,hb,fun j hj => (edge_two_iff (hb j (by omega)) q hq _ _).mp (he j hj)⟩
  · rintro ⟨ht,hb,he⟩
    exact ⟨ht,hb,fun j hj => (edge_two_iff (hb j (by omega)) q hq _ _).mpr (he j hj)⟩

theorem t240_two_iff :
    (∃ C, wordIter 240 (template 0 240 C) = template 0 243 C) ↔
    ∃ F, Primitive (F 0) ∧ Chain 2 30 F := by
  rw [t240_chain_iff]
  exact exists_congr fun _ => and_congr_right fun _ => chain_two_iff 8 (by decide)

end Rec0Rotation
