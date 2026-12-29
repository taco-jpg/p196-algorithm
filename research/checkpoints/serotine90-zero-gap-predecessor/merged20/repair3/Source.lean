import P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder

/-! SOURCE_ONLY_UNCOMPILED.
The SAME E -> C -> R -> B history excludes B4=10.
All physical premises are discharged by the later full12 actual attachment. -/
namespace P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem predecessor_ten
    (a z : Nat) (hz : z ≤ 1)
    (hBack : 0 = (a + z) / 10)
    (hEmit : 10 + 10 * ((a + 1) / 10) = 2 * a + 1 + z) :
    a = 4 := by
  have ha : a ≤ 9 := by omega
  by_cases h9 : a = 9
  · have hz0 : z = 0 := by omega
    rw [h9, hz0] at hEmit
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hEmit
    omega
  · have hQ : (a + 1) / 10 = 0 := by omega
    rw [hQ] at hEmit
    omega

private theorem predecessor_four
    (a z : Nat) (hz : z ≤ 1)
    (hBack : 0 = (a + z) / 10)
    (hEmit : 4 + 10 * ((a + 1) / 10) = 2 * a + 1 + z) :
    a = 1 := by
  have ha : a ≤ 9 := by omega
  by_cases h9 : a = 9
  · have hz0 : z = 0 := by omega
    rw [h9, hz0] at hEmit
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hEmit
    omega
  · have hQ : (a + 1) / 10 = 0 := by omega
    rw [hQ] at hEmit
    omega

theorem two_flat_ten_forces_one
    (r c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hrBack : 0 = (r + x) / 10)
    (hcBack : 0 = (c + y) / 10)
    (hrEmit : 10 + 10 * ((r + 1) / 10) = 2 * r + 1 + x)
    (hcEmit : r + 10 * ((c + 1) / 10) = 2 * c + 1 + y) :
    r = 4 ∧ c = 1 := by
  have hr := predecessor_ten r x hx hrBack hrEmit
  have hc : 4 + 10 * ((c + 1) / 10) = 2 * c + 1 + y := by
    simpa only [hr] using hcEmit
  exact ⟨hr, predecessor_four c y hy hcBack hc⟩

private theorem back_four (K : Nat) : K - 1 - 3 = K - 4 := by omega
private theorem back_five (K : Nat) : K - 1 - 4 = K - 5 := by omega
private theorem three_or_twelve_lower
    (x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1) :
    2 ≤ (3 + 9 * x + y) % 10 := by
  have hxCases : x = 0 ∨ x = 1 := by omega
  rcases hxCases with hx0 | hx1
  · subst x
    omega
  · subst x
    omega

theorem growing_forced_fourth_lower_two
    (e : Nat → Nat) (K : Nat) (he : Admissible K e)
    (hK : 5 ≤ K) (hGrow : carry e K = 1)
    (hThird : e 3 = 3 + 9 * carry e (K - 3)) :
    2 ≤ nextColumns e K 4 := by
  have h3 : 3 < K := Nat.lt_of_lt_of_le (by decide : 3 < 5) hK
  have h4 : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) hK
  have hx := carry_bounded e K he.2.2.1 (K - 3) (Nat.sub_le K 3)
  have hy := carry_bounded e K he.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hDelay : extended e K (K - 4) =
      (3 + 9 * carry e (K - 3) + carry e (K - 4)) % 10 := by
    simpa only [Nat.reduceAdd, back_four, hThird] using
      folded_delay_update e K 3 h3 he.2.2.2.1
  have hLower := three_or_twelve_lower
    (carry e (K - 3)) (carry e (K - 4)) hx hy
  have hEmit := folded_emission_overflow e K 4 h4 hGrow
  rw [hDelay] at hEmit
  omega

theorem physical_s12_fifth_ne_ten
    (e c r : Nat → Nat) (K L a : Nat)
    (he : Admissible K e) (hc : Admissible L c) (hr : Admissible L r)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrowE : carry e K = 1) (hFlatC : carry c L = 0)
    (hFlatR : carry r L = 0)
    (hMapE : ∀ i, i < L → nextColumns e K i = c i)
    (hMapC : ∀ i, i < L → nextColumns c L i = r i)
    (hForced : S12ForcedThreeOlderPorts r c e L K a) :
    S12ForcedThreeOlderPorts r c e L K a ∧ nextColumns r L 4 ≠ 10 := by
  refine ⟨hForced, ?_⟩
  intro hTen
  have h4 : 4 < L := by omega
  have hPorts := hForced
  rcases hPorts with ⟨_hA, _hR3, hLowR4, hBackR4,
    _hC3, hLowC4, hBackC4, _hBackE1, _hE1, _hLowE2,
    _hE2, hE3, _hLowE4⟩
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
  have hEmitR : 10 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [hTen, Nat.reduceAdd, hLowR5, hBackR4,
      hLowR4, back_five, Nat.add_zero] using
      next_column_no_overflow r L 4 h4 hr.2.2.2.1 hFlatR
  have hEmitC : r 4 + 10 * ((c 4 + 1) / 10) =
      2 * c 4 + 1 + carry c (L - 5) := by
    simpa only [hMapC 4 h4, Nat.reduceAdd, hLowC5, hBackC4,
      hLowC4, back_five, Nat.add_zero] using
      next_column_no_overflow c L 4 h4 hc.2.2.2.1 hFlatC
  have hOne := (two_flat_ten_forces_one
    (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5))
    hx hy hBackR hBackC hEmitR hEmitC).2
  have hLower := growing_forced_fourth_lower_two e K he hK hGrowE hE3
  rw [hMapE 4 h4] at hLower
  omega

#print axioms two_flat_ten_forces_one
#print axioms growing_forced_fourth_lower_two
#print axioms physical_s12_fifth_ne_ten
end P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction
