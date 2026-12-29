import P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
import P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar

/-! SOURCE_ONLY_UNCOMPILED.
The SAME growing E -> C history cannot sustain the B4=12 fifth profile.
The induction uses its actual low and reverse carries at every active index.
The complete physical B4!=10 parent is retained by the final endpoint. -/
namespace P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder
open P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
open P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem reverse_successor (K n : Nat) :
    K - 1 - n = K - (n + 1) := by omega

private theorem back_four (K : Nat) : K - 1 - 3 = K - 4 := by omega
private theorem back_five (K : Nat) : K - 1 - 4 = K - 5 := by omega

private theorem last_active_from_five (K : Nat) (hK : 5 ≤ K) :
    4 ≤ K - 1 ∧ K - 1 < K := by omega

private theorem previous_from_four (n : Nat) (h : 4 ≤ n + 1)
    (hne : n + 1 ≠ 4) : 4 ≤ n := by omega

private theorem four_not_zero (h : 4 ≤ (0 : Nat)) : False := by omega

private theorem growing_nine_step_scalar
    (a b z w : Nat) (ha : a ≤ 18)
    (hE : 0 = (a + z) / 10)
    (hC : 0 = (b + w) / 10)
    (hEmit : b = (a + 1) % 10 + 9) :
    a = 9 ∧ b = 9 ∧ z = 0 ∧ w = 0 ∧ (a + 1) / 10 = 1 := by
  have hb : b ≤ 9 := by omega
  have hB : b = 9 := by omega
  have hMod : (a + 1) % 10 = 0 := by omega
  have hA : a = 9 := by omega
  exact ⟨hA, hB, by omega, by omega, by omega⟩

private def NineRunState (e c : Nat → Nat) (K L n : Nat) : Prop :=
  e n = 9 ∧ carry e (n + 1) = 1 ∧
  carry e (K - (n + 1)) = 0 ∧ carry c (L - (n + 1)) = 0

private theorem nine_run_step
    (e c : Nat → Nat) (K L n : Nat)
    (he : Admissible K e) (hc : Admissible L c)
    (hLK : L = K + 1) (hGrow : carry e K = 1)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hi : n + 1 < K) (hState : NineRunState e c K L n) :
    NineRunState e c K L (n + 1) := by
  rcases hState with ⟨hNine, hLow, hBackE, hBackC⟩
  have hn : n < K := Nat.lt_trans (Nat.lt_succ_self n) hi
  have hiC : n + 1 < L := by
    rw [hLK]
    exact Nat.lt_trans hi (Nat.lt_succ_self K)
  have hDelay : extended e K (K - (n + 1)) = 9 := by
    simpa only [reverse_successor, hNine, hBackE,
      Nat.add_zero, Nat.reduceMod] using
      folded_delay_update e K n hn he.2.2.2.1
  have hEmit : c (n + 1) = (e (n + 1) + 1) % 10 + 9 := by
    simpa only [hMapE (n + 1) hiC, hLow, hDelay] using
      folded_emission_overflow e K (n + 1) hi hGrow
  have hFoldE := folded_carry_transition e K (n + 1) hi he.2.2.2.1
  have hFoldC := folded_carry_transition c L (n + 1) hiC hc.2.2.2.1
  have hReverseE : 0 =
      (e (n + 1) + carry e (K - ((n + 1) + 1))) / 10 := by
    simpa only [reverse_successor, hBackE] using hFoldE.2
  have hReverseC : 0 =
      (c (n + 1) + carry c (L - ((n + 1) + 1))) / 10 := by
    simpa only [reverse_successor, hBackC] using hFoldC.2
  have hScalar := growing_nine_step_scalar
    (e (n + 1)) (c (n + 1))
    (carry e (K - ((n + 1) + 1))) (carry c (L - ((n + 1) + 1)))
    (he.2.2.1 (n + 1) hi) hReverseE hReverseC hEmit
  have hNextLow : carry e ((n + 1) + 1) = 1 := by
    calc
      carry e ((n + 1) + 1) = (e (n + 1) + 1) / 10 := by
        simpa only [hLow] using hFoldE.1
      _ = 1 := hScalar.2.2.2.2
  exact ⟨hScalar.1, hNextLow, hScalar.2.2.1, hScalar.2.2.2.1⟩

theorem growing_nine_tail_obstruction
    (e c : Nat → Nat) (K L : Nat)
    (he : Admissible K e) (hc : Admissible L c)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrow : carry e K = 1)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hHead : e 0 = 12) (hE4 : e 4 = 9)
    (hLow5 : carry e 5 = 1)
    (hBack5E : carry e (K - 5) = 0)
    (hBack5C : carry c (L - 5) = 0) : False := by
  have hBase : NineRunState e c K L 4 := by
    simpa only [NineRunState, Nat.reduceAdd] using
      (show e 4 = 9 ∧ carry e 5 = 1 ∧
        carry e (K - 5) = 0 ∧ carry c (L - 5) = 0 from
        ⟨hE4, hLow5, hBack5E, hBack5C⟩)
  have hAll : ∀ n, 4 ≤ n → n < K → NineRunState e c K L n := by
    intro n
    induction n with
    | zero =>
      intro hLower _
      exact False.elim (four_not_zero hLower)
    | succ n ih =>
      intro hLower hUpper
      by_cases hBaseIndex : n + 1 = 4
      · simpa only [hBaseIndex] using hBase
      · have hn4 := previous_from_four n hLower hBaseIndex
        have hnK : n < K := Nat.lt_trans (Nat.lt_succ_self n) hUpper
        exact nine_run_step e c K L n he hc hLK hGrow hMapE hUpper
          (ih hn4 hnK)
  have hLastBounds := last_active_from_five K hK
  have hLast := hAll (K - 1) hLastBounds.1 hLastBounds.2
  have hSym : e 0 = e (K - 1) := by
    simpa only [Nat.sub_zero] using he.2.2.2.1 0 he.1
  exact (by decide : (12 : Nat) ≠ 9) (hHead.symm.trans (hSym.trans hLast.1))

private theorem flat_twelve_select
    (b r c x y : Nat) (hB : b = 12)
    (h : MatchedFlatFifthPorts b r c x y) : c = 2 ∧ y = 0 := by
  rcases h with h12 | h14 | h15 | h16
  · exact ⟨h12.2.2.1, h12.2.2.2.2⟩
  · have hOther := h14.1
    exact False.elim (by omega)
  · have hOther := h15.1
    exact False.elim (by omega)
  · have hOther := h16.1
    exact False.elim (by omega)

private theorem small_two_select
    (c a eps back inner : Nat) (hC : c = 2)
    (h : SmallGrowingFifthPorts c a eps back inner) :
    a = 9 ∧ eps = 1 ∧ back = 0 ∧ inner = 0 ∧ (a + eps) / 10 = 1 := by
  rcases h with hZero | hNine
  · have hThree := hZero.1
    exact False.elim (by omega)
  · have hEq := hNine.2.2.2.1
    have hBack : back = 0 := by omega
    have hInner : inner = 0 := hNine.2.2.1.trans hBack
    exact ⟨hNine.1, hNine.2.1, hBack, hInner, hNine.2.2.2.2⟩

private theorem four_active (K L : Nat) (hK : 5 ≤ K) (hLK : L = K + 1) :
    4 < K ∧ 4 < L := by omega

theorem physical_s12_fifth_ne_twelve
    (e c r : Nat → Nat) (K L a : Nat)
    (he : Admissible K e) (hc : Admissible L c) (hr : Admissible L r)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrowE : carry e K = 1) (hFlatC : carry c L = 0)
    (hFlatR : carry r L = 0)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hMapC : ∀ i, i < L → nextColumns c L i = r i)
    (hForced : S12ForcedThreeOlderPorts r c e L K a)
    (hHeadE : e 0 = 12) :
    (S12ForcedThreeOlderPorts r c e L K a ∧ nextColumns r L 4 ≠ 10) ∧
    nextColumns r L 4 ≠ 12 := by
  have hOld := physical_s12_fifth_ne_ten
    e c r K L a he hc hr hK hLK hGrowE hFlatC hFlatR hMapE hMapC hForced
  refine ⟨hOld, ?_⟩
  intro hTwelve
  have hActive := four_active K L hK hLK
  have h4K : 4 < K := hActive.1
  have h4 : 4 < L := hActive.2
  have h3 : 3 < K := Nat.lt_trans (by decide : 3 < 4) h4K
  have hPorts := hForced
  rcases hPorts with ⟨_hA, _hR3, hLowR4, hBackR4,
    _hC3, hLowC4, hBackC4, _hBackE1, _hE1, _hLowE2,
    _hE2, hE3, hLowE4⟩
  have hx := carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hy := carry_bounded c L hc.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hFoldR := folded_carry_transition r L 4 h4 hr.2.2.2.1
  have hFoldC := folded_carry_transition c L 4 h4 hc.2.2.2.1
  have hBackR : 0 = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [back_five, hBackR4] using hFoldR.2
  have hBackC : 0 = (c 4 + carry c (L - 5)) / 10 := by
    simpa only [back_five, hBackC4] using hFoldC.2
  have hLowR5 : carry r 5 = (r 4 + 1) / 10 := by
    simpa only [Nat.reduceAdd, hLowR4] using hFoldR.1
  have hLowC5 : carry c 5 = (c 4 + 1) / 10 := by
    simpa only [Nat.reduceAdd, hLowC4] using hFoldC.1
  have hEmitR : nextColumns r L 4 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [Nat.reduceAdd, hLowR5, hBackR4,
      hLowR4, back_five, Nat.add_zero] using
      next_column_no_overflow r L 4 h4 hr.2.2.2.1 hFlatR
  have hEmitC : r 4 + 10 * ((c 4 + 1) / 10) =
      2 * c 4 + 1 + carry c (L - 5) := by
    simpa only [hMapC 4 h4, Nat.reduceAdd, hLowC5, hBackC4,
      hLowC4, back_five, Nat.add_zero] using
      next_column_no_overflow c L 4 h4 hc.2.2.2.1 hFlatC
  have hFlat := flat_four_value_predecessor_profiles
    (nextColumns r L 4) (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5))
    hx hy hBackR hBackC hEmitR hEmitC (Or.inl hTwelve)
  have hSelectC := flat_twelve_select
    (nextColumns r L 4) (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5))
    hTwelve hFlat.1
  have hEps := carry_bounded e K he.2.2.1 (K - 3) (Nat.sub_le K 3)
  have hBack := carry_bounded e K he.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hInner := carry_bounded e K he.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hFoldE := folded_carry_transition e K 4 h4K he.2.2.2.1
  have hBackE : carry e (K - 4) = (e 4 + carry e (K - 5)) / 10 := by
    simpa only [back_five] using hFoldE.2
  have hDelay : extended e K (K - 4) =
      (3 + 9 * carry e (K - 3) + carry e (K - 4)) % 10 := by
    simpa only [Nat.reduceAdd, back_four, hE3] using
      folded_delay_update e K 3 h3 he.2.2.2.1
  have hEmitE : c 4 = (e 4 + carry e (K - 3)) % 10 +
      (3 + 9 * carry e (K - 3) + carry e (K - 4)) % 10 := by
    simpa only [hMapE 4 h4, hLowE4, hDelay] using
      folded_emission_overflow e K 4 h4K hGrowE
  have hGrowing := small_growing_fifth_profiles
    (c 4) (e 4) (carry e (K - 3)) (carry e (K - 4)) (carry e (K - 5))
    (he.2.2.1 4 h4K) hEps hBack hInner hBackE hEmitE (Or.inl hSelectC.1)
  have hSelectE := small_two_select
    (c 4) (e 4) (carry e (K - 3)) (carry e (K - 4)) (carry e (K - 5))
    hSelectC.1 hGrowing.1
  have hLowE5 : carry e 5 = (e 4 + carry e (K - 3)) / 10 := by
    simpa only [Nat.reduceAdd, hLowE4] using hFoldE.1
  exact growing_nine_tail_obstruction e c K L he hc hK hLK hGrowE hMapE
    hHeadE hSelectE.1 (hLowE5.trans hSelectE.2.2.2.2)
    hSelectE.2.2.2.1 hSelectC.2

#print axioms growing_nine_tail_obstruction
#print axioms physical_s12_fifth_ne_twelve
end P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
