import P196.Direct196Nongrowth.Earlier000FourteenBinaryThirdIncoming
import P196.Actual196FourteenSourceNineReturnSlice03

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The SAME older growing predecessor is refined through its third column.
Accepted growing_actual_interior_balance is reused for interior differences.
Only the specific emitted12 boundary at the second column needs a new scalar
edge lemma. Both original input bits and all prior actual maps are retained.
-/
namespace P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FourteenBinaryThirdIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem active_four (K i : Nat) (hK : 4 ≤ K) (hi : i ≤ 3) :
    i < K := by omega
private theorem bit_cases (a : Nat) (ha : a ≤ 1) : a = 0 ∨ a = 1 := by omega
private theorem upper_one (K : Nat) (hK : 4 ≤ K) : K - 1 + 1 = K := by omega
private theorem upper_two (K : Nat) (hK : 4 ≤ K) : K - 2 + 1 = K - 1 := by omega
private theorem next_back_two (K : Nat) : K - 1 - 1 = K - 2 := by omega
private theorem third_difference_bounds (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    1 ≤ 3 + 3 * a + 2 * b ∧ 3 + 3 * a + 2 * b ≤ 8 := by omega
private theorem third_target (a b : Nat) :
    10 + 5 * a + 2 * b = (7 + 2 * a) + (3 + 3 * a + 2 * b) := by omega

/-- The target12 boundary beyond the existing interior-difference range. -/
private theorem twelve_second_edge (n z r : Nat)
    (hn : n ≤ 18) (hz : z ≤ 1) (hr : r ≤ 1)
    (hc : z = (n + r) / 10)
    (he : 12 = (n + 1) % 10 + (12 + z) % 10) :
    z = 1 ∧ n = 18 ∧ (n + 1) / 10 = z := by
  rcases bit_cases z hz with hZ | hZ
  · subst hZ
    simp only [Nat.reduceAdd, Nat.reduceMod] at he
    omega
  · subst hZ
    simp only [Nat.reduceAdd, Nat.reduceMod] at he
    omega

theorem three_ten_binary_growing_ports
    (q : Nat → Nat) (K a b : Nat) (ha : Admissible K q)
    (hK : 4 ≤ K) (haBit : a ≤ 1) (hbBit : b ≤ 1)
    (hGrow : carry q K = 1)
    (h0 : nextColumns q K 0 = 3)
    (h1 : nextColumns q K 1 = 10 + 2 * a)
    (h2 : nextColumns q K 2 = 10 + 5 * a + 2 * b) :
    carry q K = 1 ∧ nextWidth q K = K + 1 ∧
    q 0 = 12 ∧ carry q 1 = 1 ∧
    carry q (K - 1) ≤ 1 ∧ carry q (K - 2) ≤ 1 ∧
    a ≤ carry q (K - 1) ∧
    q 1 = 7 + 2 * a + 9 * carry q (K - 1) ∧
    q 2 = 3 + 3 * a + 2 * b + 9 * carry q (K - 2) ∧
    carry q 2 = carry q (K - 1) ∧
    carry q 3 = carry q (K - 2) := by
  have hPrefix := Actual196FourteenSourceNineReturnSlice.prefix_four (nextColumns q K)
  rw [h0, h1, h2] at hPrefix
  have hFrame := Actual196FourteenSourceNineReturnSlice.growing_four_frame
    3 (10 + 2 * a) (10 + 5 * a + 2 * b) (nextColumns q K 3)
    (by decide) (by decide) q K ha hK hGrow hPrefix
  have hQ0 : q 0 = 12 := hFrame.1
  have hLow1 : carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    simp only [hQ0, Nat.reduceAdd, Nat.reduceDiv]
  have hBack1Bound : carry q (K - 1) ≤ 1 :=
    carry_bounded q K ha.2.2.1 (K - 1) (Nat.sub_le K 1)
  have hBack2Bound : carry q (K - 2) ≤ 1 :=
    carry_bounded q K ha.2.2.1 (K - 2) (Nat.sub_le K 2)
  have hUpper1 : carry q (K - 1 + 1) = 1 := by
    simpa only [upper_one K hK] using hGrow
  have hFirst :
      a ≤ carry q (K - 1) ∧
      q 1 = 7 + 2 * a + 9 * carry q (K - 1) ∧
      carry q 2 = carry q (K - 1) := by
    rcases bit_cases a haBit with hA | hA
    · have hInterior := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
        q K 1 3 7 1 ha (by decide) (active_four K 1 hK (by decide))
        hGrow (by decide) (by decide) (by decide)
        (by simpa only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] using hQ0)
        hLow1 hUpper1
        (by simpa only [hA, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd] using h1)
      refine ⟨by simpa only [hA] using Nat.zero_le (carry q (K - 1)), ?_, ?_⟩
      · simpa only [hA, Nat.mul_zero, Nat.add_zero] using hInterior.1
      · exact hInterior.2
    · have hDelay := folded_delay_update q K 0
        (active_four K 0 hK (by decide)) ha.2.2.2.1
      simp only [Nat.reduceAdd, Nat.sub_zero, hQ0] at hDelay
      have hEmit := folded_emission_overflow q K 1
        (active_four K 1 hK (by decide)) hGrow
      rw [h1, hA, hLow1, hDelay] at hEmit
      have hReverse := (folded_carry_transition q K 1
        (active_four K 1 hK (by decide)) ha.2.2.2.1).2
      simp only [next_back_two] at hReverse
      have hEdge := twelve_second_edge (q 1) (carry q (K - 1)) (carry q (K - 2))
        (ha.2.2.1 1 (active_four K 1 hK (by decide)))
        hBack1Bound hBack2Bound hReverse hEmit
      refine ⟨by simpa only [hA, hEdge.1] using (Nat.le_refl 1), ?_, ?_⟩
      · simpa only [hA, hEdge.1, Nat.reduceMul, Nat.reduceAdd] using hEdge.2.1
      · change (q 1 + carry q 1) / 10 = carry q (K - 1)
        simpa only [hLow1] using hEdge.2.2
  have hUpper2 : carry q (K - 2 + 1) = carry q (K - 1) := by
    rw [upper_two K hK]
  have hBounds := third_difference_bounds a b haBit hbBit
  have hThird := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 (7 + 2 * a) (3 + 3 * a + 2 * b) (carry q (K - 1))
    ha (by decide) (active_four K 2 hK (by decide)) hGrow
    hBounds.1 hBounds.2 (Nat.lt_succ_of_le hBack1Bound)
    (by simpa only [Nat.reduceSub] using hFirst.2.1)
    hFirst.2.2 hUpper2 (h2.trans (third_target a b))
  exact ⟨hGrow, by simp only [nextWidth, hGrow, Nat.one_ne_zero, if_false],
    hQ0, hLow1, hBack1Bound, hBack2Bound, hFirst.1, hFirst.2.1,
    hThird.1, hFirst.2.2, hThird.2⟩

theorem actual196_fourteen_binary_older_growing_ports
    (t H a b : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1) (hbBit : b ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2 + 9 * b) :
    (((∃ r R c C,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * b ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = b) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * b ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = b) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * b ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = b) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * b ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * b ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = b) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * b ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * b + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2))) := by
  have hOld := actual196_fourteen_binary_three_predecessors_third
    t H a b d ht hH haBit hbBit hd h0 h1 h2
  obtain ⟨r, R, c, C, e, K, hr, hc, he, hRH, hCH, hKH, hK5,
    hWidthR, hMapR, hWidthC, hMapC, hWidthE, hMapE, hRawR, hRawC,
    hCarryE, hIterC, hWholeC, hIterE, hWholeE, hC2, hBackC3, hLowC3⟩ := hOld.2
  have hK4 : 4 ≤ K := Nat.le_trans (by decide : 4 ≤ 5) hK5
  have hC4 : 4 ≤ C := by
    simpa only [hCH] using Nat.le_trans (by decide : 4 ≤ 6) hH
  have hE0 : nextColumns (columnSum e K) K 0 = 3 :=
    (hMapE 0 (active_four C 0 hC4 (by decide))).trans hRawC.2.2.1
  have hE1 : nextColumns (columnSum e K) K 1 = 10 + 2 * a :=
    (hMapE 1 (active_four C 1 hC4 (by decide))).trans hRawC.2.2.2.1
  have hE2 : nextColumns (columnSum e K) K 2 = 10 + 5 * a + 2 * b :=
    (hMapE 2 (active_four C 2 hC4 (by decide))).trans hC2
  have hPorts := three_ten_binary_growing_ports (columnSum e K) K a b
    (canonical_admissible _ _ _ he) hK4 haBit hbBit hCarryE hE0 hE1 hE2
  exact ⟨hOld, r, R, c, C, e, K, hr, hc, he, hRH, hCH, hKH, hK5,
    hWidthR, hMapR, hWidthC, hMapC, hWidthE, hMapE, hRawR, hRawC,
    hCarryE, hIterC, hWholeC, hIterE, hWholeE, hC2, hBackC3, hLowC3, hPorts⟩

#print axioms three_ten_binary_growing_ports
#print axioms actual196_fourteen_binary_older_growing_ports
end P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderPorts
