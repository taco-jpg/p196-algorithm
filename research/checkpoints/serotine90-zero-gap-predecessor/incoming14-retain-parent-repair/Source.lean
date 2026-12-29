import P196.Direct196Nongrowth.Earlier000FourteenBinaryActual
import P196.Actual196TwoFourteenOuterAncestry

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
The accepted head1 obstruction and accepted [3,10+2a] flat inverse
force the older actual predecessor to grow. The previously supplied
third-column bit remains correlated with the SAME two flat predecessors.
All old two-step conclusions and full active maps are retained.
No generic inverse or head1 supplier is reproved.
-/
namespace P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderGrowth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FourteenBinaryActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem active_six (L i : Nat) (hL : 6 ≤ L) (hi : i ≤ 1) : i < L := by omega
private theorem before_six (K L : Nat) (hL : 6 ≤ L) (hNext : L ≤ K + 1) :
    5 ≤ K := by omega
private theorem binary_nonzero (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) : c = 1 := by omega
private theorem oldest_time (t : Nat) : (t - 2) - 1 = t - 3 := by omega
private theorem age_three (t : Nat) (h : 0 < t - 2) : 3 ≤ t := by omega
private theorem three_steps_time (t : Nat) (ht : 3 ≤ t) : t - 3 + 3 = t := by omega

theorem actual196_three_ten_binary_incoming_grows
    (t L a : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (haBit : a ≤ 1)
    (hd : Canonical (orbit 196 t) d L)
    (h0 : columnSum d L 0 = 3)
    (h1 : columnSum d L 1 = 10 + 2 * a) :
    ∃ e K, Canonical (orbit 196 (t - 1)) e K ∧ K + 1 = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 1 := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    t L d (Nat.le_trans (by decide : 4 ≤ 6) hL) hd
  obtain ⟨e, K, he, hWidth, hMap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hWidth
  have hK5 : 5 ≤ K := before_six K L hL
    (by simpa only [hWidth] using Agent124.PrefixK.nextWidth_le_succ q K)
  have hK2 : 2 ≤ K := Nat.le_trans (by decide : 2 ≤ 5) hK5
  have hK3 : 3 ≤ K := Nat.le_trans (by decide : 3 ≤ 5) hK5
  have hK4 : 4 ≤ K := Nat.le_trans (by decide : 4 ≤ 5) hK5
  have he0 : nextColumns q K 0 = 3 :=
    (hMap 0 (active_six L 0 hL (by decide))).trans h0
  have he1 : nextColumns q K 1 = 10 + 2 * a :=
    (hMap 1 (active_six L 1 hL (by decide))).trans h1
  have hCarry : carry q K = 1 := by
    by_cases hFlat : carry q K = 0
    · have hPrefix := Actual196FourteenSourceNineReturnSlice.prefix_two (nextColumns q K)
      rw [he0, he1] at hPrefix
      have hNo := Actual196FourteenSourceNineReturnSlice.nongrowing_prefix
        q K 2 [3, 10 + 2 * a] ha hK2 hFlat hPrefix
      have hSource := Actual196TwoFourteenOuterAncestry.three_ten_plus_nongrowing_prefix
        a (Nat.lt_succ_of_le haBit) (SevenColumnProjection.wordPrefix q 2) hNo
      have hQ0 := congrArg (fun s : List Nat => s.getD 0 0) hSource
      have hQ1 := congrArg (fun s : List Nat => s.getD 1 0) hSource
      change q 0 = 1 at hQ0
      change q 1 = 15 + a at hQ1
      have hPrevAge := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
        (t - 1) K e hK4 he
      have hLarge : 11 ≤ q 1 := by
        rw [hQ1]
        exact Nat.le_trans (by decide : 11 ≤ 15) (Nat.le_add_right 15 a)
      exact False.elim (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
        (t - 1) K e hPrevAge hK3 he hQ0 hLarge)
    · exact binary_nonzero _ (carry_bounded q K ha.2.2.1 K (Nat.le_refl K)) hFlat
  have hKL : K + 1 = L := by
    simpa only [nextWidth, hCarry, Nat.one_ne_zero, if_false] using hWidth
  exact ⟨e, K, he, hKL, hK5, hWidth, hMap, hCarry⟩

theorem actual196_fourteen_binary_three_predecessors
    (t H a b : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1) (hbBit : b ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2 + 9 * b) :
    (∃ r R c C,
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
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i)) := by
  have hOld := actual196_fourteen_binary_two_predecessors
    t H a b d ht hH haBit hbBit hd h0 h1 h2
  have hOriginalResult := hOld
  obtain ⟨r, R, c, C, hr, hc, hRH, hCH, hWidthR, hMapR,
    hWidthC, hMapC, hRawR, hRawC, hIterOld, hWholeOld⟩ := hOld
  have hC6 : 6 ≤ C := by simpa only [hCH] using hH
  obtain ⟨e, K, heOld, hKC, hK5, hWidthE, hMapE, hCarryE⟩ :=
    actual196_three_ten_binary_incoming_grows (t - 2) C a c hC6 haBit hc
      hRawC.2.2.1 hRawC.2.2.2.1
  have he : Canonical (orbit 196 (t - 3)) e K := by
    simpa only [oldest_time t] using heOld
  have hKH : K + 1 = H := hKC.trans hCH
  have hPositiveC := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    (t - 2) C c (Nat.le_trans (by decide : 4 ≤ 6) hC6) hc
  have hT3 := age_three t hPositiveC
  have hTime := LychrelCertificates.orbit_add 196 (t - 3) 3
  rw [three_steps_time t hT3] at hTime
  obtain ⟨f, hf, hRep⟩ := iterPairs_representation
    (orbit 196 (t - 3)) e (columnSum e K) K 3 he (fun _ _ => rfl)
  rw [← hTime] at hf
  obtain ⟨hIterWidth, hCols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) f d (iterPairs (columnSum e K) K 3).1 H hf hd
  have hWhole : ∀ i, i < H →
      (iterPairs (columnSum e K) K 3).2 i = columnSum d H i := by
    intro i hi
    have hi' : i < (iterPairs (columnSum e K) K 3).1 := hIterWidth.symm ▸ hi
    exact (hRep i hi').symm.trans (hCols i hi')
  exact ⟨hOriginalResult, r, R, c, C, e, K, hr, hc, he, hRH, hCH, hKH, hK5,
    hWidthR, hMapR, hWidthC, hMapC, hWidthE, hMapE, hRawR, hRawC,
    hCarryE, hIterOld, hWholeOld, hIterWidth, hWhole⟩

#print axioms actual196_three_ten_binary_incoming_grows
#print axioms actual196_fourteen_binary_three_predecessors

end P196.Direct196Nongrowth.Earlier000FourteenBinaryOlderGrowth
