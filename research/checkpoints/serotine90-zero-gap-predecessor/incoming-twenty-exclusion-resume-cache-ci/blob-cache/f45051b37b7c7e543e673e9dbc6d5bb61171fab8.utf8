import P196.Direct196Nongrowth.Earlier000NineFourthScalar

/-! SOURCE_ONLY_UNCOMPILED research checkpoint.
Scalar component of a proposed terminal D2=1,G3=14 exclusion.
The growing-output bound is public for SAME-ancestor compositions. -/
namespace P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

private theorem scalar_two_rows
    (a b c x y z : Nat)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10) = 2 * b + y) :
    a ≤ 1 ∧ b ≤ 4 := by
  have ha : a ≤ 9 := by omega
  have hb : b ≤ 9 := by omega
  have hc : c ≤ 9 := by omega
  have hBQ : b / 10 = 0 := by omega
  rw [hBQ] at hBC
  have hb4 : b ≤ 4 := by omega
  refine ⟨?_, hb4⟩
  by_cases ha9 : a = 9
  · rw [ha9] at hAB
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hAB
    omega
  · have hAQ : (a + 1) / 10 = 0 := by omega
    rw [hAQ] at hAB
    omega

theorem reverse_zero_fifth_small
    (a b c x y z : Nat)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10) = 2 * b + y) :
    a ≤ 1 ∧ b ≤ 4 := by
  exact scalar_two_rows a b c x y z hA hB hC hAB hBC

private theorem delay_back_four (K : Nat) : K - 1 - 3 = K - 4 := by omega

private theorem four_plus_bit_mod_lower (b : Nat) (hb : b ≤ 1) :
    4 ≤ (4 + b) % 10 := by
  have hSmall : 4 + b < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall]
  omega

private theorem growing_fourth_lower_core
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 = 4) :
    4 ≤ nextColumns q K 4 := by
  have h3 : 3 < K := Nat.lt_of_lt_of_le (by decide : 3 < 5) hK
  have h4 : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) hK
  have hBit := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hDelay : extended q K (K - 4) = (4 + carry q (K - 4)) % 10 := by
    simpa only [Nat.reduceAdd, delay_back_four, hThird] using
      folded_delay_update q K 3 h3 hq.2.2.2.1
  have hEmit := folded_emission_overflow q K 4 h4 hGrow
  rw [hDelay] at hEmit
  have hLower := four_plus_bit_mod_lower (carry q (K - 4)) hBit
  omega

theorem growing_fourth_lower_of_third_four
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 = 4) :
    4 ≤ nextColumns q K 4 := by
  exact growing_fourth_lower_core q K hq hK hGrow hThird

#print axioms reverse_zero_fifth_small
#print axioms growing_fourth_lower_of_third_four
end P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
