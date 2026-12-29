import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
A growing output with three consecutive active coefficients a,b,0
and b at least eleven has a at most b. Thus 13,12,0 is impossible.
The threshold ten is false; a closed admissible counterexample is included.
All ports belong to the SAME physical row. No P196 closure is claimed.
-/
namespace P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem subtract_one (i : Nat) : i + 2 - 1 = i + 1 := by omega

private theorem back_index (L i : Nat) : L - 1 - i = L - (i + 1) := by omega

private theorem large_left_digit (x y : Nat)
    (hy : y ≤ 9) (h : 11 ≤ x + y) : 2 ≤ x := by omega

private theorem zero_back_large_front (a c b : Nat)
    (ha : a ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1)
    (hz : (a + b) % 10 = 0) (hh : 2 ≤ (a + c) % 10) :
    a = 9 ∧ c = 0 ∧ b = 1 := by omega

private theorem delayed_high (d : Nat) (h : 11 ≤ 9 + d) : 2 ≤ d := by omega

private theorem previous_front_bounded (a c d : Nat)
    (ha : a ≤ 18) (hc : c ≤ 1) (hd0 : 2 ≤ d) (hd9 : d ≤ 9)
    (hm : (a + 1) % 10 = d) (hz : (a + c) / 10 = 0) :
    (a + c) % 10 ≤ d := by omega

private theorem reflected_output (q : Nat → Nat) (L i : Nat)
    (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L) :
    backOutput q L i = (q i + carry q (L - 1 - i)) % 10 := by
  unfold backOutput output
  rw [← hs i hi]

private theorem extended_digit_bounded (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : extended q L i ≤ 9 := by
  unfold extended
  split
  · exact output_bounded q i
  · exact Nat.le_trans (carry_bounded q L ha.2.2.1 L (Nat.le_refl L))
      (by decide : 1 ≤ 9)

theorem growing_high_zero_preceding_le
    (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hIndex : i + 2 < L + 1)
    (hHigh : 11 ≤ nextColumns q L (i + 1))
    (hZero : nextColumns q L (i + 2) = 0) :
    nextColumns q L i ≤ nextColumns q L (i + 1) := by
  have hz := next_zero_overflow q L (i + 2) ha.1 hc hIndex hZero
  have hi2 : i + 2 < L := hz.2.1
  have hi1 : i + 1 < L :=
    Nat.lt_trans (Nat.lt_succ_self (i + 1)) hi2
  have hi0 : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi1
  have hBackZero : backOutput q L (i + 1) = 0 := by
    simpa only [subtract_one i] using hz.2.2.2
  have hBackMod : (q (i + 1) + carry q (L - 1 - (i + 1))) % 10 = 0 :=
    (reflected_output q L (i + 1) ha.2.2.2.1 hi1).symm.trans hBackZero
  let delay : Nat := extended q L (L - (i + 1))
  have hDelayBound : delay ≤ 9 :=
    extended_digit_bounded q L (L - (i + 1)) ha
  have hMidEmission : nextColumns q L (i + 1) =
      (q (i + 1) + carry q (i + 1)) % 10 + delay :=
    folded_emission_overflow q L (i + 1) hi1 hc
  have hLargeFront : 2 ≤ (q (i + 1) + carry q (i + 1)) % 10 :=
    large_left_digit _ delay hDelayBound (hMidEmission ▸ hHigh)
  have hInv := zero_back_large_front
    (q (i + 1)) (carry q (i + 1)) (carry q (L - 1 - (i + 1)))
    (ha.2.2.1 (i + 1) hi1)
    (carry_bounded q L ha.2.2.1 (i + 1) (Nat.le_of_lt hi1))
    (carry_bounded q L ha.2.2.1 (L - 1 - (i + 1))
      (Nat.le_trans (Nat.sub_le (L - 1) (i + 1)) (Nat.sub_le L 1)))
    hBackMod hLargeFront
  have hMidShape : nextColumns q L (i + 1) = 9 + delay := by
    simpa only [hInv.1, hInv.2.1] using hMidEmission
  have hDelayPositive : 2 ≤ delay := delayed_high delay (hMidShape ▸ hHigh)
  have hBackOne : carry q (L - (i + 1)) = 1 := by
    simpa only [hInv.1, hInv.2.2] using
      (folded_carry_transition q L (i + 1) hi1 ha.2.2.2.1).2
  have hDelayEquation : (q i + 1) % 10 = delay := by
    simpa only [back_index L i, hBackOne] using
      (folded_delay_update q L i hi0 ha.2.2.2.1).symm
  have hFrontBound : (q i + carry q i) % 10 ≤ delay :=
    previous_front_bounded (q i) (carry q i) delay
      (ha.2.2.1 i hi0)
      (carry_bounded q L ha.2.2.1 i (Nat.le_of_lt hi0))
      hDelayPositive hDelayBound hDelayEquation hInv.2.1
  calc
    nextColumns q L i =
        (q i + carry q i) % 10 + extended q L (L - i) :=
      folded_emission_overflow q L i hi0 hc
    _ ≤ delay + 9 := Nat.add_le_add hFrontBound
      (extended_digit_bounded q L (L - i) ha)
    _ = 9 + delay := Nat.add_comm delay 9
    _ = nextColumns q L (i + 1) := hMidShape.symm

theorem growing_no_thirteen_twelve_zero
    (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hIndex : i + 2 < L + 1) :
    ¬ (nextColumns q L i = 13 ∧
      nextColumns q L (i + 1) = 12 ∧ nextColumns q L (i + 2) = 0) := by
  intro h
  have hHigh : 11 ≤ nextColumns q L (i + 1) :=
    h.2.1.symm ▸ (by decide : 11 ≤ 12)
  have hBound := growing_high_zero_preceding_le q L i ha hc hIndex hHigh h.2.2
  have hFalse : ¬ (13 ≤ 12) := by decide
  exact hFalse (by simpa only [h.1, h.2.1] using hBound)

def thresholdTenCounterWord (i : Nat) : Nat :=
  ([18, 18, 10, 9, 0, 0, 0, 0, 9, 10, 18, 18] : List Nat).getD i 0

theorem threshold_ten_counterexample :
    Admissible 12 thresholdTenCounterWord ∧
    carry thresholdTenCounterWord 12 = 1 ∧
    nextColumns thresholdTenCounterWord 12 1 = 18 ∧
    nextColumns thresholdTenCounterWord 12 2 = 10 ∧
    nextColumns thresholdTenCounterWord 12 3 = 0 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    have h : ∀ j : Fin 12, thresholdTenCounterWord j.val ≤ 18 := by decide
    exact h ⟨i, hi⟩
  · intro i hi
    have h : ∀ j : Fin 12,
        thresholdTenCounterWord j.val =
          thresholdTenCounterWord (12 - 1 - j.val) := by decide
    exact h ⟨i, hi⟩
  · intro i hi hmid
    have h : ∀ j : Fin 12, j.val = 12 - 1 - j.val →
        thresholdTenCounterWord j.val % 2 = 0 := by decide
    exact h ⟨i, hi⟩ hmid

#print axioms growing_high_zero_preceding_le
#print axioms growing_no_thirteen_twelve_zero
#print axioms threshold_ten_counterexample

end P196.Direct196Nongrowth.GrowingHighZeroPredecessorBound
