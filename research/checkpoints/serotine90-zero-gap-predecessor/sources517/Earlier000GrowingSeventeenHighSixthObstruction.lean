import P196.Actual196FourteenSourceEighteenOneGrowing

/-! SOURCE_ONLY_UNCOMPILED.
The SAME growing B-to-S column 6 contradicts the upper reflected zero port.
All active-index bounds are explicit. No actual-orbit conclusion is asserted here. -/
namespace P196.Direct196Nongrowth.Earlier000GrowingSeventeenHighSixthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem high_quotient_one (x c : Nat)
    (hxLow : 10 ≤ x) (hxHigh : x ≤ 18) (hc : c ≤ 1) :
    (x+c)/10 = 1 := by
  omega

private theorem high_growth_emission (x : Nat)
    (hxLow : 13 ≤ x) (hxHigh : x ≤ 18) :
    12 ≤ (x+1)%10 + 8 := by
  omega

private theorem high_zero_reverse_impossible (x c : Nat)
    (hx : 12 ≤ x) (hZero : 0 = (x+c)/10) : False := by
  omega

/-- A growing row with B5=17 and B6≥13 cannot emit reflected S carry zero at S−6. -/
theorem physical_growing_seventeen_high_sixth_impossible
    (b s : Nat → Nat) (B S : Nat)
    (hb : Admissible B b) (hs : Admissible S s)
    (hB : 7 ≤ B) (hS : 7 ≤ S)
    (hGrow : carry b B = 1)
    (hMap : nextColumns b B 6 = s 6)
    (hb5 : b 5 = 17) (hb6 : 13 ≤ b 6)
    (hBackS : carry s (S-6) = 0) : False := by
  have hB5 : 5 < B := Nat.lt_of_lt_of_le (by decide : 5 < 7) hB
  have hB6 : 6 < B := Nat.lt_of_lt_of_le (by decide : 6 < 7) hB
  have hS6 : 6 < S := Nat.lt_of_lt_of_le (by decide : 6 < 7) hS
  have hb6Bound := hb.2.2.1 6 hB6
  have hbLow5 := carry_bounded b B hb.2.2.1 5 (Nat.le_of_lt hB5)
  have hbLow6 : carry b 6 = 1 := by
    change (b 5 + carry b 5)/10 = 1
    rw [hb5]
    exact high_quotient_one 17 (carry b 5) (by decide) (by decide) hbLow5
  have hbBack7 := carry_bounded b B hb.2.2.1 (B-7) (Nat.sub_le B 7)
  have hbReverse := (folded_carry_transition b B 6 hB6 hb.2.2.2.1).2
  simp only [Nat.sub_sub, Nat.reduceAdd] at hbReverse
  have hbBack6 : carry b (B-6) = 1 := by
    rw [hbReverse]
    exact high_quotient_one (b 6) (carry b (B-7))
      (Nat.le_trans (by decide : 10 ≤ 13) hb6) hb6Bound hbBack7
  have hDelay : extended b B (B-6) = 8 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hb5, hbBack6, Nat.reduceMod] using
      folded_delay_update b B 5 hB5 hb.2.2.2.1
  have hEmit := folded_emission_overflow b B 6 hB6 hGrow
  rw [hMap, hbLow6, hDelay] at hEmit
  have hsHigh : 12 ≤ s 6 := by
    rw [hEmit]
    exact high_growth_emission (b 6) hb6 hb6Bound
  have hsReverse := (folded_carry_transition s S 6 hS6 hs.2.2.2.1).2
  rw [hBackS] at hsReverse
  exact high_zero_reverse_impossible (s 6) (carry s (S-1-6)) hsHigh hsReverse

#print axioms physical_growing_seventeen_high_sixth_impossible
end P196.Direct196Nongrowth.Earlier000GrowingSeventeenHighSixthObstruction
