import P196.Boundaries.Scalar240.Suffixes.Tail
import P196.Boundaries.Scalar240.Gauge.GaugeLists
import P196.Boundaries.Scalar240.OuterColumns.ExceptionalPrefix

/-! Every observed prefix of an accepted W20 edge satisfies the partial
checker. The inward carry comes from the actual omitted reversed suffix.
Existing append and length theorems supply the normalization split. -/
namespace W20ScalarT240.ExceptionalPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem low_prefix_getD (A B : List Nat) (c i : Nat)
    (hi : i < A.length) :
    (norm (A ++ B) c).1.getD i 0 = (norm A c).1.getD i 0 := by
  have hn : i < (norm A c).1.length := by
    simpa only [norm_length_eq] using hi
  rw [norm_append_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

private theorem high_prefix_getD (A B : List Nat) (c i : Nat)
    (hi : i < A.length) :
    (norm (A ++ B).reverse c).1.reverse.getD i 0 =
      (norm A.reverse (norm B.reverse c).2).1.reverse.getD i 0 := by
  have hn : i < (norm A.reverse (norm B.reverse c).2).1.reverse.length := by
    simpa only [List.length_reverse, norm_length_eq] using hi
  rw [List.reverse_append, norm_append_eq, List.reverse_append]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

private theorem partialRaw_getD (t : Nat) (A : List Nat) (c i : Nat)
    (hi : i < A.length) :
    (partialRaw t A c).getD i 0 =
      (norm A (leftLow t (cut t))).1.getD i 0 +
        (if clock t = 0 then (norm A.reverse c).1.reverse.getD i 0
         else if i = 0 then leftHighDigit t (cut t + 19)
         else (norm A.reverse c).1.reverse.getD (i - 1) 0) := by
  simp only [partialRaw, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]
  rfl

/-- The observed raw cells use the actual omitted-suffix carry. -/
theorem rawWindow_take_partialRaw (width t : Nat) (A B : List Nat)
    (hk : A.length ≤ width) :
    (rawWindow width t (A ++ B)).take A.length =
      partialRaw t A (norm B.reverse (scalarCarry t)).2 := by
  have hraw : (rawWindow width t (A ++ B)).length = width + 1 := by
    simp only [rawWindow, List.length_append, List.length_map,
      List.length_range, List.length_singleton]
  have hleft : ((rawWindow width t (A ++ B)).take A.length).length = A.length := by
    rw [List.length_take, hraw, Nat.min_eq_left (by omega)]
  have hright : (partialRaw t A (norm B.reverse (scalarCarry t)).2).length =
      A.length := by
    simp only [partialRaw, List.length_map, List.length_range]
  apply W20ScalarGauge.list_eq_of_getD _ _ (hleft.trans hright.symm)
  intro i hi
  have hiA : i < A.length := by simpa only [hleft] using hi
  have hiw : i < width := by omega
  have htake : ((rawWindow width t (A ++ B)).take A.length).getD i 0 =
      (rawWindow width t (A ++ B)).getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiA]
  rw [htake, rawWindow_getD width t i (A ++ B) hiw,
    partialRaw_getD t A (norm B.reverse (scalarCarry t)).2 i hiA,
    low_prefix_getD A B (leftLow t (cut t)) i hiA]
  by_cases hg : clock t = 0
  · simp only [if_pos hg]
    rw [high_prefix_getD A B (scalarCarry t) i hiA]
  · simp only [if_neg hg]
    by_cases hz : i = 0
    · simp only [if_pos hz]
    · simp only [if_neg hz]
      rw [high_prefix_getD A B (scalarCarry t) (i - 1) (by omega)]

/-- Necessary prefix condition for an actual accepted W20 edge. This includes
k=width, where the omitted suffix is empty and its carry is scalarCarry t.
On a moving edge the observed destination loses one cell. -/
theorem edge_partial_prefix (width t : Nat) (src dst : List Nat) (k : Nat)
    (h : edgeB width t src dst = true) (ht : t < 240)
    (hk0 : 0 < k) (hkw : k ≤ width) :
    partialEdgeB t (src.take k) (dst.take (k - advance t))
      (norm (src.drop k).reverse (scalarCarry t)).2 = true := by
  simp only [edgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_hw, hs⟩, _hd⟩, hb⟩, hdb⟩, _hlo⟩, hhi⟩, hout⟩
  have hlen : (src.take k).length = k := by
    rw [List.length_take, hs, Nat.min_eq_left hkw]
  have hbAll : ∀ x ∈ src, x ≤ 18 := by
    intro x hx
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hb x hx
  have hbSrc : (src.take k).all (fun x => decide (x ≤ 18)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    exact List.all_eq_true.mp hb x (List.mem_of_mem_take hx)
  have hbDst : (dst.take (k - advance t)).all (fun x => decide (x ≤ 18)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    exact List.all_eq_true.mp hdb x (List.mem_of_mem_take hx)
  have hbSuffix : ∀ x ∈ (src.drop k).reverse, x ≤ 18 := by
    intro x hx
    have hm : x ∈ src.take k ++ src.drop k :=
      List.mem_append.mpr (Or.inr (List.mem_reverse.mp hx))
    rw [List.take_append_drop] at hm
    exact hbAll x hm
  have hc : (norm (src.drop k).reverse (scalarCarry t)).2 ≤ 1 :=
    norm_carry_le_one _ _ hbSuffix (scalarCarry_le_one t)
  have hhigh :
      (norm (src.take k).reverse
        (norm (src.drop k).reverse (scalarCarry t)).2).2 = leftHigh t (cut t) := by
    have hh := hhi
    rw [← List.take_append_drop k src] at hh
    simpa only [List.reverse_append, norm_append_eq] using hh
  have hraw : (rawWindow width t src).take k =
      partialRaw t (src.take k) (norm (src.drop k).reverse (scalarCarry t)).2 := by
    have hh := rawWindow_take_partialRaw width t (src.take k) (src.drop k)
      (by simpa only [hlen] using hkw)
    rw [List.take_append_drop, hlen] at hh
    exact hh
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨ht, ?_⟩, hbSrc⟩, hbDst⟩, hc⟩, hhigh⟩, ?_⟩
  · simpa only [hlen] using hk0
  · by_cases hm : advance t = 1
    · simp only [hm, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hout ⊢
      constructor
      · rw [← hraw]
        simpa only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hk0] using hout.1
      · rw [← hraw, List.drop_take, hout.2]
    · have hm0 : advance t = 0 := by
        by_cases hz : t % 4 = 0
        · simp [advance, hz] at hm
        · simp [advance, hz]
      simp only [hm, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hout
      simp only [if_neg hm, decide_eq_true_eq]
      rw [hm0, Nat.sub_zero]
      rw [← hraw, ← hout.1, List.take_take, Nat.min_eq_left hkw]

#print axioms rawWindow_take_partialRaw
#print axioms edge_partial_prefix

end W20ScalarT240.ExceptionalPrefix
