import P196.Boundaries.Seam76.ResetCaps.CapNorm
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourExecution

namespace N228GuardedCaps
open Agent120.Neutral MovingWall N76CycleLift N76Construction.WidthFour
set_option Elab.async false

private theorem zip_two_ends (A B : List Nat) (a b u v : Nat)
    (hAB : A.length = B.length) :
    List.zipWith (· + ·) (a :: (A ++ [u])) (b :: (B ++ [v])) =
      (a + b) :: (List.zipWith (· + ·) A B ++ [u + v]) := by
  rw [List.zipWith_cons_cons, List.zipWith_append hAB]
  rfl

/-- Both ends of the complete window are explicit; the actual middle
normalizations remain in its interior. -/
theorem capped_window_shape (f : Frame) (h b z : Nat) (M : List Nat)
    (hf : CapFacts f h b z) (hM : ∀ v ∈ M, v ≤ 18) :
    ∃ W : List Nat, W.length = M.length + 3 ∧
      frameWindow f (cappedWord h b z M) = firstValue f h b :: (W ++ [lastValue f z]) := by
  rcases hf with ⟨hl, hr, hh, hb, hz, hzr, _, _, _, hlhead, halign, _, _⟩
  have hlo := capped_low_norm h b z f.lowIn M hh hb hz hl hM
  have hhi := capped_high_norm h b z f.highIn M hb hzr hM
  let d := (h + f.lowIn) % 10
  let e := (18 * b + (h + f.lowIn) / 10) % 10
  let c := (norm 10 M b).2
  let L := (norm 10 M b).1
  let H := (norm 10 M.reverse 0).1.reverse
  let D := (h + b) % 10
  let E := (18 * b + (norm 10 M.reverse 0).2) % 10
  let l := f.lowHead0.headD 0
  let q := z + f.highIn
  have hL : L.length = M.length := norm_length 10 M b
  have hH : H.length = M.length := by simp [H, norm_length]
  have hw : frameWindow f (cappedWord h b z M) =
      List.zipWith (· + ·)
        (([d, e] ++ (L ++ [c, z])) ++ [l])
        (highPad f h b ++ (([D, E] ++ (H ++ [0, q])) ++ f.highRight0)) := by
    unfold frameWindow
    rw [hlo, hhi]
    simp only [Prod.fst, Prod.snd, if_pos rfl, ite_true]
    rw [hlhead]
    simp only [highPad, ite_true, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.append_assoc, List.cons_append]
    rfl
  let A := e :: (L ++ [c, z])
  have hA : A.length = M.length + 3 := by simp [A, hL]
  rcases halign with ⟨hp, hright⟩ | ⟨hp, hright⟩
  · let B := E :: (H ++ [0, q])
    have hB : B.length = M.length + 3 := by simp [B, hH]
    let r := f.highRight0.headD 0
    have hne : f.highRight0 ≠ [] := by intro hn; rw [hn] at hright; simp at hright
    have hfval : firstValue f h b = d + D := by simp only [firstValue, hp, if_pos rfl]; rfl
    have hrval : lastValue f z = l + r := by simp only [lastValue, if_neg hne]; rfl
    refine ⟨List.zipWith (· + ·) A B, ?_, ?_⟩
    · simp only [List.length_zipWith, hA, hB, Nat.min_self]
    · rw [hw, hp, hright, hfval, hrval]
      simpa only [A, B, List.nil_append, List.append_assoc, List.cons_append] using
        zip_two_ends A B d D l r (hA.trans hB.symm)
  · let B := [D, E] ++ (H ++ [0])
    have hB : B.length = M.length + 3 := by simp [B, hH]
    let k := (highPad f h b).headD 0
    have hne : highPad f h b ≠ [] := by intro hn; rw [hn] at hp; simp at hp
    have hfval : firstValue f h b = d + k := by simp only [firstValue, if_neg hne]; rfl
    have hrval : lastValue f z = l + q := by simp only [lastValue, hright, if_pos rfl]; rfl
    refine ⟨List.zipWith (· + ·) A B, ?_, ?_⟩
    · simp only [List.length_zipWith, hA, hB, Nat.min_self]
    · rw [hw, hp, hright, hfval, hrval]
      simpa only [A, B, List.append_nil, List.append_assoc, List.cons_append] using
        zip_two_ends A B d k l q (hA.trans hB.symm)

theorem capped_window_guards (f : Frame) (h b z : Nat) (M : List Nat)
    (hf : CapFacts f h b z) (hM : ∀ v ∈ M, v ≤ 18) :
    (frameWindow f (cappedWord h b z M)).take f.move = f.targetLeft ∧
      (frameWindow f (cappedWord h b z M)).drop
        (f.move + (cappedWord h b z M).length) = f.targetRight := by
  obtain ⟨W, hW, hwindow⟩ := capped_window_shape f h b z M hf hM
  rcases hf with ⟨_, _, _, _, _, _, hm, _, _, _, _, hleft, hright⟩
  have hmove : f.move = 0 ∨ f.move = 1 := by omega
  rw [hwindow, cappedWord_length, hleft, hright]
  rcases hmove with hm | hm
  · have he : M.length + 4 = W.length + 1 := by omega
    simp only [hm, if_pos rfl, ite_true, List.take_zero, Nat.zero_add, he,
      List.drop_succ_cons, List.drop_left, and_self]
  · have he : 1 + (M.length + 4) = (W ++ [lastValue f z]).length + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    simp only [hm, Nat.one_ne_zero, if_false, List.take_succ_cons, List.take_zero,
      he, List.drop_succ_cons, List.drop_length, and_self]

#print axioms capped_window_shape
#print axioms capped_window_guards
end N228GuardedCaps
