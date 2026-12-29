import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
The growing neutral-nine orientation low0/reverse1/output-reverse1
cannot reach the finite reverse-carry boundary. This is distinct from
the retained GeneralGrowingNineTail low1/reverse0/output-reverse0 API.
All rows, widths, indices and the growing map stay supplied and fixed. -/
namespace P196.Direct196Nongrowth.GrowingZeroLowNineTail

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

theorem zero_low_nine_step_core
    (a b x y : Nat) (ha : a ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBackA : 1 = (a + x) / 10)
    (hEmit : b = a % 10) (hBackB : 1 = (b + y) / 10) :
    a = 9 ∧ a / 10 = 0 ∧ x = 1 ∧ y = 1 := by
  have hMod := Nat.mod_lt a (by decide : 0 < 10)
  have hB : b = 9 := by omega
  have hA : a = 9 := by omega
  refine ⟨hA, ?_, ?_, ?_⟩
  · rw [hA]
    decide
  · omega
  · omega

private def ZeroLowNineState (q f : Nat → Nat) (K L n : Nat) : Prop :=
  q n = 9 ∧ carry q (n + 1) = 0 ∧
  carry q (K - (n + 1)) = 1 ∧ carry f (L - (n + 1)) = 1

private theorem back_index (K n : Nat) : K - 1 - n = K - (n + 1) := by omega

private theorem zero_low_nine_step
    (q f : Nat → Nat) (K L n : Nat)
    (hq : Admissible K q) (hf : Admissible L f)
    (hLK : L = K + 1) (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = f i)
    (hNext : n + 1 < K) (hState : ZeroLowNineState q f K L n) :
    ZeroLowNineState q f K L (n + 1) := by
  obtain ⟨hNine, hLow, hBackQ, hBackF⟩ := hState
  have hCurrent : n < K := Nat.lt_trans (Nat.lt_succ_self n) hNext
  have hKLe : K ≤ L := by simpa only [hLK] using Nat.le_succ K
  have hOutputActive : n + 1 < L := Nat.lt_of_lt_of_le hNext hKLe
  have hDelay : extended q K (K - (n + 1)) = 0 := by
    simpa only [back_index, hNine, hBackQ, Nat.reduceAdd, Nat.reduceMod] using
      folded_delay_update q K n hCurrent hq.2.2.2.1
  have hEmit : f (n + 1) = q (n + 1) % 10 := by
    simpa only [hLow, Nat.add_zero, hDelay] using
      (hMap (n + 1) hOutputActive).symm.trans
        (folded_emission_overflow q K (n + 1) hNext hGrow)
  have hQReverse : 1 =
      (q (n + 1) + carry q (K - ((n + 1) + 1))) / 10 := by
    simpa only [back_index, hBackQ] using
      (folded_carry_transition q K (n + 1) hNext hq.2.2.2.1).2
  have hFReverse : 1 =
      (f (n + 1) + carry f (L - ((n + 1) + 1))) / 10 := by
    simpa only [back_index, hBackF] using
      (folded_carry_transition f L (n + 1) hOutputActive hf.2.2.2.1).2
  have hStep := zero_low_nine_step_core (q (n + 1)) (f (n + 1))
    (carry q (K - ((n + 1) + 1))) (carry f (L - ((n + 1) + 1)))
    (hq.2.2.1 (n + 1) hNext)
    (carry_bounded q K hq.2.2.1 (K - ((n + 1) + 1))
      (Nat.sub_le K ((n + 1) + 1)))
    (carry_bounded f L hf.2.2.1 (L - ((n + 1) + 1))
      (Nat.sub_le L ((n + 1) + 1)))
    hQReverse hEmit hFReverse
  refine ⟨hStep.1, ?_, hStep.2.2.1, hStep.2.2.2⟩
  change (q (n + 1) + carry q (n + 1)) / 10 = 0
  rw [hLow, Nat.add_zero]
  exact hStep.2.1

private theorem last_index (start K : Nat) (hStart : start < K) :
    start + (K - 1 - start) = K - 1 ∧ K - 1 < K ∧ (K - 1) + 1 = K := by
  omega

theorem growing_zero_low_nine_tail_impossible
    (q f : Nat → Nat) (K L start : Nat)
    (hq : Admissible K q) (hf : Admissible L f)
    (hLK : L = K + 1) (hStart : start < K)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = f i)
    (hNine : q start = 9)
    (hLow : carry q (start + 1) = 0)
    (hBackQ : carry q (K - (start + 1)) = 1)
    (hBackF : carry f (L - (start + 1)) = 1) : False := by
  have hBase : ZeroLowNineState q f K L start := ⟨hNine, hLow, hBackQ, hBackF⟩
  have hOffsets : ∀ k, start + k < K →
      ZeroLowNineState q f K L (start + k) := by
    intro k
    induction k with
    | zero =>
      intro _hUpper
      exact hBase
    | succ k ih =>
      intro hUpper
      have hNext : start + k + 1 < K := hUpper
      have hCurrent : start + k < K :=
        Nat.lt_trans (Nat.lt_succ_self (start + k)) hNext
      exact zero_low_nine_step q f K L (start + k) hq hf hLK hGrow hMap
        hNext (ih hCurrent)
  obtain ⟨hLastIndex, hLastUpper, hLastSuccessor⟩ := last_index start K hStart
  have hLastActive : start + (K - 1 - start) < K := by
    rw [hLastIndex]
    exact hLastUpper
  have hLast : ZeroLowNineState q f K L (K - 1) := by
    have hState := hOffsets (K - 1 - start) hLastActive
    rw [hLastIndex] at hState
    exact hState
  have hImpossible := hLast.2.2.1
  rw [hLastSuccessor, Nat.sub_self] at hImpossible
  change (0 : Nat) = 1 at hImpossible
  cases hImpossible

private theorem bit_zero_of_not_one (a : Nat) (ha : a ≤ 1) (hNot : a ≠ 1) :
    a = 0 := by omega

theorem growing_zero_low_nine_output_reverse_zero
    (q f : Nat → Nat) (K L start : Nat)
    (hq : Admissible K q) (hf : Admissible L f)
    (hLK : L = K + 1) (hStart : start < K)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = f i)
    (hNine : q start = 9)
    (hLow : carry q (start + 1) = 0)
    (hBackQ : carry q (K - (start + 1)) = 1) :
    carry f (L - (start + 1)) = 0 := by
  have hBound := carry_bounded f L hf.2.2.1 (L - (start + 1))
    (Nat.sub_le L (start + 1))
  have hNot : carry f (L - (start + 1)) ≠ 1 := by
    intro hOne
    exact growing_zero_low_nine_tail_impossible q f K L start
      hq hf hLK hStart hGrow hMap hNine hLow hBackQ hOne
  exact bit_zero_of_not_one (carry f (L - (start + 1))) hBound hNot

#print axioms zero_low_nine_step_core
#print axioms growing_zero_low_nine_tail_impossible
#print axioms growing_zero_low_nine_output_reverse_zero
end P196.Direct196Nongrowth.GrowingZeroLowNineTail
