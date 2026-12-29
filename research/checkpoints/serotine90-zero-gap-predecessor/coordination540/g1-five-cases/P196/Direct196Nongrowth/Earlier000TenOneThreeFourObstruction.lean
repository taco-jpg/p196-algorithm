import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
import P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The SAME growing Q->U edge bounds the next column directly.
Q5=3 is incompatible with two reflected-one ports at U6,V6.
Q5=4 is incompatible with three reflected-zero ports at U6,V6,R6.
The scalar obstructions are existing accepted public theorems. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Actual196BSecondNongrowingRootOneGrowingRestriction
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
open P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem sixth_indices (K L : Nat)
    (hK : 7 ≤ K) (hLK : L = K + 1) :
    5 < K ∧ 6 < K ∧ 6 < L := by omega

private theorem incompatible_bounds (a : Nat)
    (hUpper : a ≤ 13) (hLower : 14 ≤ a) : False := by omega

private theorem four_le_next (a : Nat)
    (h : 4 ≤ a + 1) : 3 ≤ a := by omega

private theorem sixth_output_bounds
    (q u : Nat → Nat) (K L A : Nat)
    (hq : Admissible K q) (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ5 : q 5 = A) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0) :
    A ≤ u 6 + 1 ∧ u 6 ≤ A + 10 := by
  obtain ⟨h5K, h6K, h6L⟩ := sixth_indices K L hK hLK
  have hz : carry q (K - 6) < 2 :=
    Nat.lt_succ_of_le (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
  have hPrev : 0 = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQB5] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hy : SevenColumn.carry (A + 9 * 0) (carry q (K - 6)) = 0 := by
    simpa only [SevenColumn.carry, Nat.mul_zero, Nat.add_zero, hQ5] using hPrev.symm
  have hDelay : extended q K (K - 6) = (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hMap6 : nextColumns q K 6 = u 6 := hMap 6 h6L
  have hEmit : u 6 = SevenColumn.lowDigit (q 6) 0 +
      SevenColumn.lowDigit (A + 9 * 0) (carry q (K - 6)) := by
    simpa only [SevenColumn.lowDigit, Nat.mul_zero, Nat.add_zero,
      hQL6, hDelay, hQ5] using
      hMap6.symm.trans (folded_emission_overflow q K 6 h6K hGrow)
  exact growing_output_bounds A 0 (u 6) (q 6) (carry q (K - 6))
    (by decide) hz hy hEmit

theorem physical_qthree_one_one_impossible
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hcU : carry u L = 0)
    (hQ5 : q 5 = 3) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0)
    (hUL6 : carry u 6 = 1)
    (hUB6 : carry u (L - 6) = 1)
    (hVB6 : carry (nextColumns u L) (L - 6) = 1) : False := by
  have hBounds := sixth_output_bounds q u K L 3 hq hK hLK
    hGrow hMap hQ5 hQL6 hQB5
  have hUpper : u 6 ≤ 13 := by simpa only [Nat.reduceAdd] using hBounds.2
  let v := nextColumns u L
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hVB6Named : carry v (L - 6) = 1 := hVB6
  have h6L : 6 < L := (sixth_indices K L hK hLK).2.2
  have hUL7 : carry u 7 = (u 6 + 1) / 10 := by
    change (u 6 + carry u 6) / 10 = (u 6 + 1) / 10
    rw [hUL6]
  have hA : 1 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hB : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6Named] using
      (folded_carry_transition v L 6 h6L hv.2.2.2.1).2
  have hAB : v 6 + 10 * ((u 6 + 1) / 10 + 1) =
      2 * u 6 + 1 + carry u (L - 7) := by
    have h := next_column_no_overflow u L 6 h6L hu.2.2.2.1 hcU
    change v 6 + 10 * (carry u 7 + carry u (L - 6)) =
      2 * u 6 + carry u 6 + carry u (L - 1 - 6) at h
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL7, hUB6, hUL6] using h
  have hLower := reverse_one_fifth_lower
    (u 6) (v 6) (carry u (L - 7)) (carry v (L - 7))
    (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
    hA hB hAB
  exact incompatible_bounds (u 6) hUpper hLower

theorem physical_qfour_zero_triple_impossible
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hQ5 : q 5 = 4) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0)
    (hUL6 : carry u 6 = 1)
    (hVL6 : carry (nextColumns u L) 6 = 0)
    (hUB6 : carry u (L - 6) = 0)
    (hVB6 : carry (nextColumns u L) (L - 6) = 0)
    (hRB6 : carry (nextColumns (nextColumns u L) L) (L - 6) = 0) : False := by
  have hBounds := sixth_output_bounds q u K L 4 hq hK hLK
    hGrow hMap hQ5 hQL6 hQB5
  have hLower : 3 ≤ u 6 := four_le_next (u 6) hBounds.1
  let v := nextColumns u L
  let r := nextColumns v L
  have hcVNamed : carry v L = 0 := hcV
  have hVL6Named : carry v 6 = 0 := hVL6
  have hVB6Named : carry v (L - 6) = 0 := hVB6
  have hRB6Named : carry r (L - 6) = 0 := hRB6
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcVNamed, if_true] using admissible_next v L hv
  have h6L : 6 < L := (sixth_indices K L hK hLK).2.2
  have hA : 0 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hB : 0 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6Named] using
      (folded_carry_transition v L 6 h6L hv.2.2.2.1).2
  have hC : 0 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB6Named] using
      (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
  have hAB : v 6 = (u 6 + 1) % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL6] using
      folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
  have hBC : r 6 = v 6 % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL6Named, Nat.add_zero] using
      folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hcVNamed
  exact zero_reverse_triple_impossible
    (u 6) (v 6) (r 6) (carry u (L - 7)) (carry v (L - 7))
    (carry r (L - 7)) hLower hA hB hC hAB hBC

#print axioms physical_qthree_one_one_impossible
#print axioms physical_qfour_zero_triple_impossible
end P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction
