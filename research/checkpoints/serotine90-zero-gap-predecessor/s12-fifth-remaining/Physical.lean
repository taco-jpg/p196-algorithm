import P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Exact remaining fifth-column E/C/R ports and reflected-width consequences.
All rows and carries are the supplied SAME history. The whole B12 parent remains. -/
namespace P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder
open P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar
open P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

def RemainingS12FifthPorts
    (r c e : Nat → Nat) (L K b : Nat) : Prop :=
  (b = 14 ∨ b = 15 ∨ b = 16) →
  9 ≤ K ∧
  MatchedFlatFifthPorts b (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5)) ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧
  SmallGrowingFifthPorts (c 4) (e 4) (carry e (K - 3))
    (carry e (K - 4)) (carry e (K - 5)) ∧
  carry e 5 = (e 4 + carry e (K - 3)) / 10 ∧
  (e 4 = 0 ∨ e 4 = 9) ∧
  (b = 14 →
    11 ≤ K ∧ e 3 = 12 ∧ e 4 = 9 ∧ carry e (K - 3) = 1 ∧
    carry e (K - 4) = 0 ∧ carry e (K - 5) = 0 ∧
    carry e 5 = 1 ∧ carry c (L - 5) = 1)

private theorem back_four (K : Nat) : K - 1 - 3 = K - 4 := by omega
private theorem back_five (K : Nat) : K - 1 - 4 = K - 5 := by omega
private theorem four_active (K L : Nat) (hK : 5 ≤ K) (hLK : L = K + 1) :
    4 < K ∧ 4 < L := by omega
private theorem short_width_cases (K : Nat) (hK : 5 ≤ K) :
    K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨ 9 ≤ K := by omega
private theorem third_not_eighteen (x : Nat) : 3 + 9 * x ≠ 18 := by omega
private theorem small_not_eighteen (v : Nat)
    (h : v = 0 ∨ v = 9) (h18 : v = 18) : False := by omega
private theorem small_not_six_band (v x : Nat)
    (h : v = 0 ∨ v = 9) (hBand : v = 6 + 9 * x) : False := by omega
private theorem small_not_three_band (v x : Nat)
    (h : v = 0 ∨ v = 9) (hBand : v = 3 + 9 * x) : False := by omega

private theorem small_fourth_width
    (e : Nat → Nat) (K : Nat) (he : Admissible K e) (hK : 5 ≤ K)
    (hE1 : e 1 = 18)
    (hE2 : e 2 = 6 + 9 * carry e (K - 2))
    (hE3 : e 3 = 3 + 9 * carry e (K - 3))
    (hE4 : e 4 = 0 ∨ e 4 = 9) : 9 ≤ K := by
  have h3 : 3 < K := Nat.lt_of_lt_of_le (by decide : 3 < 5) hK
  have h4 : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) hK
  rcases short_width_cases K hK with h5 | h6 | h7 | h8 | h9
  · have hSym : e 3 = e 1 := by
      simpa only [h5, Nat.reduceSub] using he.2.2.2.1 3 h3
    exact False.elim (third_not_eighteen (carry e (K - 3))
      (hE3.symm.trans (hSym.trans hE1)))
  · have hSym : e 4 = e 1 := by
      simpa only [h6, Nat.reduceSub] using he.2.2.2.1 4 h4
    exact False.elim (small_not_eighteen (e 4) hE4 (hSym.trans hE1))
  · have hSym : e 4 = e 2 := by
      simpa only [h7, Nat.reduceSub] using he.2.2.2.1 4 h4
    exact False.elim (small_not_six_band
      (e 4) (carry e (K - 2)) hE4 (hSym.trans hE2))
  · have hSym : e 4 = e 3 := by
      simpa only [h8, Nat.reduceSub] using he.2.2.2.1 4 h4
    exact False.elim (small_not_three_band
      (e 4) (carry e (K - 3)) hE4 (hSym.trans hE3))
  · exact h9

private theorem carry_fifth_width
    (e : Nat → Nat) (K : Nat) (hK : 9 ≤ K)
    (hLow5 : carry e 5 = 1)
    (hBack4 : carry e (K - 4) = 0)
    (hBack5 : carry e (K - 5) = 0) : 11 ≤ K := by
  by_cases h9 : K = 9
  · have hZero : carry e 5 = 0 := by
      simpa only [h9, Nat.reduceSub] using hBack4
    omega
  · by_cases h10 : K = 10
    · have hZero : carry e 5 = 0 := by
        simpa only [h10, Nat.reduceSub] using hBack5
      omega
    · omega

private theorem matched_middle_small
    (b r c x y : Nat) (h : MatchedFlatFifthPorts b r c x y) :
    c = 2 ∨ c = 3 := by
  rcases h with h12 | h14 | h15 | h16
  · exact Or.inl h12.2.2.1
  · exact Or.inl h14.2.2.1
  · exact Or.inr h15.2.2.1
  · exact Or.inr h16.2.2.1

private theorem fourteen_select
    (b r c x y : Nat) (hB : b = 14)
    (h : MatchedFlatFifthPorts b r c x y) : c = 2 ∧ y = 1 := by
  rcases h with h12 | h14 | h15 | h16
  · have hOther := h12.1
    exact False.elim (by omega)
  · exact ⟨h14.2.2.1, h14.2.2.2.2⟩
  · have hOther := h15.1
    exact False.elim (by omega)
  · have hOther := h16.1
    exact False.elim (by omega)

private theorem growing_two_select
    (c a eps back inner : Nat) (hC : c = 2)
    (h : SmallGrowingFifthPorts c a eps back inner) :
    a = 9 ∧ eps = 1 ∧ back = 0 ∧ inner = 0 ∧ (a + eps) / 10 = 1 := by
  rcases h with hZero | hNine
  · have hThree := hZero.1
    exact False.elim (by omega)
  · have hEq := hNine.2.2.2.1
    have hBack : back = 0 := by omega
    exact ⟨hNine.1, hNine.2.1, hBack,
      hNine.2.2.1.trans hBack, hNine.2.2.2.2⟩

theorem physical_s12_fifth_remaining_ports
    (e c r : Nat → Nat) (K L a : Nat)
    (he : Admissible K e) (hc : Admissible L c) (hr : Admissible L r)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrowE : carry e K = 1) (hFlatC : carry c L = 0)
    (hFlatR : carry r L = 0)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hMapC : ∀ i, i < L → nextColumns c L i = r i)
    (hForced : S12ForcedThreeOlderPorts r c e L K a)
    (hHeadE : e 0 = 12) :
    ((S12ForcedThreeOlderPorts r c e L K a ∧ nextColumns r L 4 ≠ 10) ∧
    nextColumns r L 4 ≠ 12) ∧
    RemainingS12FifthPorts r c e L K (nextColumns r L 4) := by
  have hOld := physical_s12_fifth_ne_twelve
    e c r K L a he hc hr hK hLK hGrowE hFlatC hFlatR hMapE hMapC hForced hHeadE
  refine ⟨hOld, ?_⟩
  intro hRemaining
  have hActive := four_active K L hK hLK
  have h4K : 4 < K := hActive.1
  have h4 : 4 < L := hActive.2
  have h3 : 3 < K := Nat.lt_trans (by decide : 3 < 4) h4K
  have hPorts := hForced
  rcases hPorts with ⟨_hA, _hR3, hLowR4, hBackR4,
    _hC3, hLowC4, hBackC4, _hBackE1, hE1, _hLowE2,
    hE2, hE3, hLowE4⟩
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
    hx hy hBackR hBackC hEmitR hEmitC (Or.inr hRemaining)
  have hSmall := matched_middle_small
    (nextColumns r L 4) (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5)) hFlat.1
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
    (he.2.2.1 4 h4K) hEps hBack hInner hBackE hEmitE hSmall
  have hLowE5 : carry e 5 = (e 4 + carry e (K - 3)) / 10 := by
    simpa only [Nat.reduceAdd, hLowE4] using hFoldE.1
  have hK9 := small_fourth_width e K he hK hE1 hE2 hE3 hGrowing.2
  refine ⟨hK9, hFlat.1, hLowR5.trans hFlat.2.1, hLowC5.trans hFlat.2.2,
    hGrowing.1, hLowE5, hGrowing.2, ?_⟩
  intro hFourteen
  have hSelectC := fourteen_select
    (nextColumns r L 4) (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5))
    hFourteen hFlat.1
  have hSelectE := growing_two_select
    (c 4) (e 4) (carry e (K - 3)) (carry e (K - 4)) (carry e (K - 5))
    hSelectC.1 hGrowing.1
  have hOneLow : carry e 5 = 1 := hLowE5.trans hSelectE.2.2.2.2
  have hK11 := carry_fifth_width e K hK9 hOneLow hSelectE.2.2.1 hSelectE.2.2.2.1
  have hThird : e 3 = 12 := by
    simpa only [hSelectE.2.1, Nat.mul_one, Nat.reduceAdd] using hE3
  exact ⟨hK11, hThird, hSelectE.1, hSelectE.2.1, hSelectE.2.2.1,
    hSelectE.2.2.2.1, hOneLow, hSelectC.2⟩

#print axioms physical_s12_fifth_remaining_ports
end P196.Direct196Nongrowth.Earlier000S12FifthRemainingPorts
