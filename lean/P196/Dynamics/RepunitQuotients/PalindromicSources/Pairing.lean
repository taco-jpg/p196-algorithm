import P196.Dynamics.RepunitQuotients.PalindromicSources.Grammar
import P196.Dynamics.RepunitQuotients.Renewal.Source

/-! Every nonempty palindromic count list has the paper's literal digit source. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

def width (counts : List Nat) : Nat := 6 + 8 * counts.length + 6 * counts.sum

def rawA (counts : List Nat) (a b : Nat) : List Nat :=
  [7, a, b] ++ counts.flatMap digitBlock ++ [2 + b, 5 + a, 0]

theorem flat_digits_length (counts : List Nat) :
    (counts.flatMap digitBlock).length = 8 * counts.length + 6 * counts.sum := by
  induction counts with
  | nil => simp
  | cons a cs ih =>
    simp only [List.flatMap_cons, List.length_append, digitBlock_length,
      List.length_cons, List.sum_cons, ih]
    omega

theorem rawA_length (counts : List Nat) (a b : Nat) : (rawA counts a b).length = width counts := by
  simp only [rawA, List.length_append, flat_digits_length, List.length_cons, List.length_nil, width]
  omega

theorem width_ge (counts : List Nat) (hne : counts ≠ []) : 14 ≤ width counts := by
  have hl : 0 < counts.length := List.length_pos_iff.mpr hne
  unfold width
  omega

theorem width_row (counts : List Nat) (hne : counts ≠ []) :
    28 + 2 * blockWidth (countBlocks counts) = 2 * width counts := by
  have hl : 0 < counts.length := List.length_pos_iff.mpr hne
  rw [countBlocks_width]
  unfold width
  omega

theorem rawA_bounded (counts : List Nat) (a b : Nat) (ha : a ≤ 4) (hb : b ≤ 7) :
    ∀ d ∈ rawA counts a b, d < 10 := by
  intro d hd
  simp only [rawA, List.mem_append] at hd
  rcases hd with (hl | hm) | hr
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    omega
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hm
    exact digitBlock_bounded v d hv
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    omega

theorem flat_compRev (counts : List Nat) :
    compRev (counts.flatMap digitBlock) = counts.reverse.flatMap (fun a => compRev (digitBlock a)) := by
  induction counts with
  | nil => simp [compRev, comp]
  | cons a cs ih =>
    simp only [List.flatMap_cons, compRev_append, ih, List.reverse_cons,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem flat_pair (counts : List Nat) :
    List.zipWith (· + ·) (counts.flatMap digitBlock)
      (counts.flatMap (fun a => compRev (digitBlock a))) = counts.flatMap coeffBlock := by
  induction counts with
  | nil => rfl
  | cons a cs ih =>
    simp only [List.flatMap_cons]
    rw [List.zipWith_append (by rw [compRev_length]), digitBlock_pair, ih]

/-- The two exterior adjustments preserve every prescribed signed difference. -/
theorem rawA_pair_half (counts : List Nat) (a b : Nat)
    (hpal : counts.reverse = counts) (ha : a ≤ 4) (hb : b ≤ 7) :
    List.zipWith (· + ·) (rawA counts a b) (compRev (rawA counts a b)) = naturalHalf counts := by
  have hhead : List.zipWith (· + ·) [7, a, b] (compRev [2 + b, 5 + a, 0]) = [16, 4, 7] := by
    have ha' : a + (9 - (5 + a)) = 4 := by omega
    have hb' : b + (9 - (2 + b)) = 7 := by omega
    simp [compRev, comp, ha', hb']
  have htail : List.zipWith (· + ·) [2 + b, 5 + a, 0] (compRev [7, a, b]) = [11, 14, 2] := by
    have ha' : 5 + a + (9 - a) = 14 := by omega
    have hb' : 2 + b + (9 - b) = 11 := by omega
    simp [compRev, comp, ha', hb']
  have hf := flat_compRev counts
  rw [hpal] at hf
  have he : (counts.flatMap digitBlock).length =
      (counts.flatMap (fun a => compRev (digitBlock a))).length := by
    rw [← hf, compRev_length]
  unfold rawA
  simp only [compRev_append, List.append_assoc]
  rw [hf, List.zipWith_append (by simp [compRev_length]),
    List.zipWith_append he, hhead, htail, flat_pair]
  simp only [naturalHalf, List.append_assoc]

theorem rawA_pairword (counts : List Nat) (a b : Nat)
    (hne : counts ≠ []) (hpal : counts.reverse = counts) (ha : a ≤ 4) (hb : b ≤ 7) :
    pairs (rawA counts a b ++ comp (rawA counts a b)) = word (row 0) (countBlocks counts) := by
  let A := rawA counts a b
  have hH : List.zipWith (· + ·) A (compRev A) = half (row 0) (countBlocks counts) :=
    (rawA_pair_half counts a b hpal ha hb).trans (naturalHalf_eq_row counts hne)
  have hs := zipWith_add_reverse_swap A (compRev A) (by rw [compRev_length])
  have hR : List.zipWith (· + ·) (comp A) A.reverse = (half (row 0) (countBlocks counts)).reverse := by
    rw [← hH]
    simpa only [compRev, List.reverse_reverse] using hs
  unfold pairs
  rw [List.reverse_append, List.zipWith_append (by simp [comp_length])]
  change List.zipWith (· + ·) A (compRev A) ++ List.zipWith (· + ·) (comp A) A.reverse = _
  rw [hH, hR]
  rfl

theorem flat_digits_sum (counts : List Nat) :
    (counts.flatMap digitBlock).sum = 22 * counts.length + 15 * counts.sum := by
  induction counts with
  | nil => simp
  | cons a cs ih =>
    simp only [List.flatMap_cons, Agent2Exterior.sum_append, digitBlock_sum,
      List.length_cons, List.sum_cons, ih]
    omega

theorem rawA_sum (counts : List Nat) (a b : Nat) :
    (rawA counts a b).sum = 14 + 22 * counts.length + 15 * counts.sum + 2 * (a + b) := by
  simp only [rawA, Agent2Exterior.sum_append, flat_digits_sum,
    List.sum_cons, List.sum_nil]
  omega

end PaperX07PalindromicSources
