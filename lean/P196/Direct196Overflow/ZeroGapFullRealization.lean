import P196.Direct196Overflow.ZeroGapAValue

/-! Complete ordinary one-predecessor realizations. Full canonical width
and centre are retained; no196 reachability or arbitrary-depth claim. -/
namespace Direct196Overflow.ZeroGapFullRealization
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option Elab.async false

private def coeff (w : List Nat) (i : Nat) : Nat := w.getD i 0

private theorem prefix_coeff (w : List Nat) (k : Nat) (hk : k ≤ w.length) :
    wordPrefix (coeff w) k = w.take k := by
  rw [wordPrefix_eq_range_map]
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  · intro i hi hj
    have hiw : i < w.length := by
      have hlen := List.length_take_le' k w
      omega
    simp [coeff, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]

private theorem coeff_bounded (w : List Nat)
    (hw : ∀ v ∈ w, v ≤ 18) (i : Nat) (hi : i < w.length) :
    coeff w i ≤ 18 := by
  have hv : w[i] ≤ 18 := hw _ (List.mem_of_getElem (rfl : w[i] = w[i]))
  simpa [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hv

private theorem coeff_symmetric (w : List Nat) (L : Nat)
    (hlen : w.length = L) (hs : w.reverse = w) :
    ∀ i, i < L → coeff w i = coeff w (L - 1 - i) := by
  intro i hi
  have hiw : i < w.length := by omega
  have he : w.reverse.getD i 0 = w.getD (w.length - 1 - i) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hiw]
  rw [hs] at he
  simpa only [coeff, hlen] using he

private def sourceA (m : Nat) : List Nat :=
  5 :: 10 :: 5 :: (List.replicate m 0 ++ [5,10,5])

private theorem sourceA_length (m : Nat) : (sourceA m).length = m + 6 := by
  simp only [sourceA, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil] <;> omega

private theorem sourceA_admissible (m : Nat) :
    Admissible (m + 6) (coeff (sourceA m)) := by
  have hlen := sourceA_length m
  have hb : ∀ v ∈ sourceA m, v ≤ 18 := by
    intro v hv
    simp only [sourceA, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hv
    omega
  have hs : (sourceA m).reverse = sourceA m := by
    simp [sourceA, List.reverse_append, List.reverse_replicate, List.append_assoc]
  refine ⟨by omega, ?_, ?_, coeff_symmetric (sourceA m) (m + 6) hlen hs, ?_⟩
  · change 0 < 5
    decide
  · intro i hi
    exact coeff_bounded (sourceA m) hb i (by omega)
  · intro i hi hc
    have hlo : 3 ≤ i := by omega
    have hhi : i < m + 3 := by omega
    have hm : i - 3 < m := by omega
    change (5 :: 10 :: 5 :: (List.replicate m 0 ++ [5,10,5])).getD i 0 % 2 = 0
    rw [show i = (i - 3) + 3 by omega]
    change (List.replicate m 0 ++ [5,10,5]).getD (i - 3) 0 % 2 = 0
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hm)]
    simp [List.getElem?_replicate, hm]

private theorem sourceA_prefix (m : Nat) :
    wordPrefix (coeff (sourceA m)) (m + 5) = ZeroGapA.source m 10 := by
  have hlen := sourceA_length m
  have hp := prefix_coeff (sourceA m) (m + 5) (by omega)
  have he : sourceA m = ZeroGapA.source m 10 ++ [5] := by
    simp [sourceA, ZeroGapA.source, List.append_assoc]
  have hpre : (ZeroGapA.source m 10).length = m + 5 := by
    simp only [ZeroGapA.source, List.length_cons, List.length_append,
      List.length_replicate, List.length_nil] <;> omega
  have ht : (sourceA m).take (m + 5) = ZeroGapA.source m 10 := by
    rw [he]
    exact List.take_left' hpre
  exact hp.trans ht

private theorem sourceB_length (m : Nat) : (ZeroGapB.source m).length = m + 4 := by
  simp only [ZeroGapB.source, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil] <;> omega

private theorem sourceB_admissible (r : Nat) :
    Admissible (2 * r + 4) (coeff (ZeroGapB.source (2 * r))) := by
  have hlen := sourceB_length (2 * r)
  have hb : ∀ v ∈ ZeroGapB.source (2 * r), v ≤ 18 := by
    intro v hv
    simp only [ZeroGapB.source, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hv
    omega
  have hs : (ZeroGapB.source (2 * r)).reverse = ZeroGapB.source (2 * r) := by
    simp [ZeroGapB.source, List.reverse_append, List.reverse_replicate,
      List.append_assoc]
  refine ⟨by omega, ?_, ?_,
    coeff_symmetric (ZeroGapB.source (2 * r)) (2 * r + 4) hlen hs, ?_⟩
  · change 0 < 5
    decide
  · intro i hi
    exact coeff_bounded (ZeroGapB.source (2 * r)) hb i (by omega)
  · intro i hi hc
    omega

private theorem sourceB_prefix (r : Nat) :
    wordPrefix (coeff (ZeroGapB.source (2 * r))) (2 * r + 4) =
      ZeroGapB.source (2 * r) := by
  have hlen := sourceB_length (2 * r)
  have hp := prefix_coeff (ZeroGapB.source (2 * r))
    (ZeroGapB.source (2 * r)).length (Nat.le_refl _)
  rw [List.take_length] at hp
  simpa only [hlen] using hp

/-- Every complete A gap has a positive ordinary predecessor with the full
claimed canonical source width. No actual196 entry claim is included. -/
theorem complete_A_has_predecessor (m : Nat) :
    ∃ n d, 0 < n ∧ Canonical n d (m + 6) ∧
      step n = 605 * (10 ^ (m + 3) + 1) := by
  have ha := sourceA_admissible m
  obtain ⟨n,d,hn,hcan,hrep⟩ :=
    valid_word_realizable (coeff (sourceA m)) (m + 6)
      ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  have hv := ZeroGapAValue.source_full_value (coeff (sourceA m)) m ha
    (sourceA_prefix m)
  exact ⟨n,d,hn,hcan,
    (step_eq_word_value n d (coeff (sourceA m)) (m + 6) hcan hrep).trans hv⟩

/-- Every even complete B gap has a positive ordinary predecessor with its
full canonical source width. The physical centre is checked explicitly. -/
theorem complete_B_has_predecessor (r : Nat) :
    ∃ n d, 0 < n ∧ Canonical n d (2 * r + 4) ∧
      step n = 66 * 10 ^ (2 * r + 2) + 55 := by
  have ha := sourceB_admissible r
  obtain ⟨n,d,hn,hcan,hrep⟩ :=
    valid_word_realizable (coeff (ZeroGapB.source (2 * r))) (2 * r + 4)
      ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  have hv := ZeroGapBValue.source_value (coeff (ZeroGapB.source (2 * r)))
    (2 * r) (sourceB_prefix r)
  exact ⟨n,d,hn,hcan,
    (step_eq_word_value n d (coeff (ZeroGapB.source (2 * r)))
      (2 * r + 4) hcan hrep).trans hv⟩

#print axioms complete_A_has_predecessor
#print axioms complete_B_has_predecessor
end Direct196Overflow.ZeroGapFullRealization
