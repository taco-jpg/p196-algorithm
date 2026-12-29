import Lean
import P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-! SOURCE_ONLY_UNCOMPILED.
The SAME G4=1,G5=10 arm uses the existing zero-low nine-tail theorem.
No nine-tail or growing-output classification is reproved. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneTenSixth
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
open P196.Direct196Nongrowth.GrowingZeroLowNineTail
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

local macro "SixthOutputBounds" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction
    `P196.Direct196Nongrowth.Earlier000TenOneThreeFourObstruction.sixth_output_bounds))

private theorem saturated_four_input
    (a z : Nat) (ha : a ≤ 18) (hz : z ≤ 1)
    (h : 14 = a % 10 + (4 + z) % 10) : a = 9 ∧ z = 1 := by
  have hm : (4 + z) % 10 = 4 + z := Nat.mod_eq_of_lt (by omega)
  rw [hm] at h
  have hMod := Nat.mod_lt a (by decide : 0 < 10)
  have hDiv := Nat.mod_add_div a 10
  omega

theorem physical_qfour_one_one_eighteen_sixth
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hQ5 : q 5 = 4) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0)
    (hUL6 : carry u 6 = 1)
    (hVL6 : carry (nextColumns u L) 6 = 0)
    (hRL6 : carry (nextColumns (nextColumns u L) L) 6 = 0)
    (hUB6 : carry u (L - 6) = 1)
    (hVB6 : carry (nextColumns u L) (L - 6) = 1)
    (hRB6 : carry (nextColumns (nextColumns u L) L) (L - 6) = 0) :
    q 6 = 9 ∧ u 6 = 14 ∧ nextColumns u L 6 = 9 ∧
    nextColumns (nextColumns u L) L 6 = 9 ∧
    nextColumns (nextColumns (nextColumns u L) L) L 6 = 18 ∧
    carry u (L - 7) = 0 ∧
    carry (nextColumns u L) (L - 7) = 1 ∧
    carry (nextColumns (nextColumns u L) L) (L - 7) = 0 := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  have hVL6' : carry v 6 = 0 := hVL6
  have hRL6' : carry r 6 = 0 := hRL6
  have hVB6' : carry v (L - 6) = 1 := hVB6
  have hRB6' : carry r (L - 6) = 0 := hRB6
  have h5K : 5 < K := by omega
  have h6K : 6 < K := by omega
  have h6L : 6 < L := by omega
  have hBounds := SixthOutputBounds q u K L 4 hq hK hLK hGrow hMap hQ5 hQL6 hQB5
  have hUpper : u 6 ≤ 14 := by simpa only [Nat.reduceAdd] using hBounds.2
  have hUL7 : carry u 7 = (u 6 + 1) / 10 := by
    change (u 6 + carry u 6) / 10 = (u 6 + 1) / 10
    rw [hUL6]
  have hA : 1 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hB : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6'] using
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
    (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7)) hA hB hAB
  have hU6 : u 6 = 14 := Nat.le_antisymm hUpper hLower
  have hDelay : extended q K (K - 6) = (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hEmit : 14 = q 6 % 10 + (4 + carry q (K - 6)) % 10 := by
    simpa only [hU6, hQL6, hDelay, hQ5, Nat.add_zero] using
      (hMap 6 h6L).symm.trans (folded_emission_overflow q K 6 h6K hGrow)
  obtain ⟨hQ6, hQB6⟩ := saturated_four_input (q 6) (carry q (K - 6))
    (hq.2.2.1 6 h6K) (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)) hEmit
  have hQL7 : carry q 7 = 0 := by
    change (q 6 + carry q 6) / 10 = 0
    simp only [hQ6, hQL6, Nat.add_zero, Nat.reduceDiv]
  have hQReverse : 1 = (9 + carry q (K - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ6, hQB6] using
      (folded_carry_transition q K 6 h6K hq.2.2.2.1).2
  have hQB7 : carry q (K - 7) = 1 := by
    have hb := carry_bounded q K hq.2.2.1 (K - 7) (Nat.sub_le K 7)
    omega
  have hUB7 : carry u (L - 7) = 0 := by
    simpa only [Nat.reduceAdd] using growing_zero_low_nine_output_reverse_zero
      q u K L 6 hq hu hLK h6K hGrow hMap hQ6 hQL7 hQB7
  have hV6 : v 6 = 9 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hU6, hUL6, hUB7,
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
  have hVB7 : carry v (L - 7) = 1 := by
    have hb := carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7)
    rw [hV6] at hB
    omega
  have hR6 : r 6 = 9 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hV6, hVL6', hVB7,
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hcV0
  have hRReverse : 0 = (9 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB6', hR6] using
      (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
  have hRB7 : carry r (L - 7) = 0 := by omega
  have hG6 : g 6 = 18 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hR6, hRL6', hRB7,
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow r L 6 h6L hr.2.2.2.1 hcR0
  exact ⟨hQ6, hU6, hV6, hR6, hG6, hUB7, hVB7, hRB7⟩

#print axioms physical_qfour_one_one_eighteen_sixth
end P196.Direct196Nongrowth.Earlier000TenOneTenSixth
