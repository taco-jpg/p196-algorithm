import P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts

/-! SOURCE_ONLY_UNCOMPILED.
The original U/V/R carry state at index6 and the SAME terminal G6≥9
force U6∈{5,6,7}. No additional Q/S premise or terminal low-column
hypothesis is required. Retain the complete18-field upstream result. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Exact original ordinary011/reflected010 balances at the next column. -/
theorem flat_seventh_five_six_seven
    (a b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAReverse : 0 = (a + x) / 10)
    (hBReverse : 1 = (b + y) / 10)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10)
    (hG : 9 ≤ g) : a = 5 ∨ a = 6 ∨ a = 7 := by
  have hAX : a + x ≤ 9 := by omega
  have hA9 : a ≤ 9 := by omega
  have hABLinear : b = 2 * a + x := by omega
  have hB9 : 9 ≤ b := by omega
  have hB18 : b ≤ 18 := by omega
  have hC9 : c ≤ 9 := by omega
  have hNotB9 : b ≠ 9 := by
    intro hNine
    have hY : y = 1 := by omega
    have hC0 : c = 0 := by
      simpa only [hNine, hY, Nat.reduceAdd, Nat.reduceMod] using hBC
    have hSmallG : g ≤ 2 := by omega
    omega
  have hB10 : 10 ≤ b := by omega
  have hBCLinear : c + 20 = 2 * b + 1 + y := by omega
  have hB14 : b ≤ 14 := by omega
  have hA5 : 5 ≤ a := by omega
  have hA7 : a ≤ 7 := by omega
  omega

/-- Preserve the whole upstream profile and narrow its next actual U column. -/
theorem physical_nine_thirteen_four_seventh_choices
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hOld : NineThirteenFourUpstream u L)
    (hG6 : 9 ≤ nextColumns (nextColumns (nextColumns u L) L) L 6) :
    NineThirteenFourUpstream u L ∧ (u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) := by
  have hSaved := hOld
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have h6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  obtain ⟨_hU4, _hU5, _hV4, _hR4, _hV5, _hR5,
    _hLowU5, _hLowV5, _hLowR5, _hBackU5, _hBackV5, _hBackR5,
    hLowU6, hLowV6, hLowR6, hBackU6, hBackV6, hBackR6⟩ := hOld
  have hLowV6Named : carry v 6 = 1 := hLowV6
  have hLowR6Named : carry r 6 = 1 := hLowR6
  have hBackV6Named : carry v (L - 6) = 1 := hBackV6
  have hBackR6Named : carry r (L - 6) = 0 := hBackR6
  have hX := carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hY := carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hZ := carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hUReverse : 0 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackU6] using
      (folded_carry_transition u L 6 h6 hu.2.2.2.1).2
  have hVReverse : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackV6Named] using
      (folded_carry_transition v L 6 h6 hv.2.2.2.1).2
  have hRReverse : 0 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackR6Named] using
      (folded_carry_transition r L 6 h6 hr.2.2.2.1).2
  have hUV : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 h6 hu.2.2.2.1 hcU
  have hVR : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowV6Named] using
      folded_emission_no_overflow v L 6 h6 hv.2.2.2.1 hVFlat
  have hRG : nextColumns r L 6 =
      (r 6 + 1) % 10 + (r 6 + carry r (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowR6Named] using
      folded_emission_no_overflow r L 6 h6 hr.2.2.2.1 hRFlat
  have hChoices := flat_seventh_five_six_seven (u 6) (v 6) (r 6)
    (nextColumns r L 6) (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
    hX hY hZ hUReverse hVReverse hRReverse hUV hVR hRG hG6
  exact ⟨hSaved, hChoices⟩

#print axioms flat_seventh_five_six_seven
#print axioms physical_nine_thirteen_four_seventh_choices
end P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh
