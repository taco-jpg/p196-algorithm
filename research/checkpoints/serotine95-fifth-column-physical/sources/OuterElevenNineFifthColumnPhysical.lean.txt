import P196.Foundations.LychrelDigitSums

set_option autoImplicit false

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical
open DecimalDigits FoldedDecimal OverflowCarryNormalization

/-- The initial 749 prefix rules out widths 3, 4, and 5 using
symmetry and the actual even central-column condition. -/
private theorem initial_width
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : q 0 = 7) (h1 : q 1 = 4) (h2 : q 2 = 9) : 6 ≤ L := by
  by_cases hw : 6 ≤ L
  · exact hw
  · have hc : L = 3 ∨ L = 4 ∨ L = 5 := by omega
    rcases hc with rfl | rfl | rfl
    · have hs := ha.2.2.2.1 0 (by decide)
      have he : q 0 = q 2 := by simpa using hs
      rw [h0, h2] at he
      omega
    · have hs := ha.2.2.2.1 1 (by decide)
      have he : q 1 = q 2 := by simpa using hs
      rw [h1, h2] at he
      omega
    · have he := ha.2.2.2.2 2 (by decide) (by decide)
      rw [h2] at he
      omega

/-- Necessary fifth-column constraints along the SAME exact iterated word.
The two new boundary carries are actual carries, not independent choices.
No extra minimum-width hypothesis, fixed clock, terminal low-row premise,
physical realization of scalar candidates, or original196 membership is
assumed or asserted. The initial749 prefix supplies every required width. -/
theorem physical_fifth_history
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : q 0 = 7) (h1 : q 1 = 4) (h2 : q 2 = 9) :
    ∀ k : Nat,
      6 ≤ (iterPairs q L k).1 ∧
      (iterPairs q L k).2 4 ≤ 18 ∧
      carry (iterPairs q L k).2 3 ≤ 1 ∧
      carry (iterPairs q L k).2 4 ≤ 1 ∧
      carry (iterPairs q L k).2 ((iterPairs q L k).1 - 4) ≤ 1 ∧
      carry (iterPairs q L k).2 ((iterPairs q L k).1 - 5) ≤ 1 ∧
      carry (iterPairs q L k).2 4 =
        ((iterPairs q L k).2 3 + carry (iterPairs q L k).2 3) / 10 ∧
      carry (iterPairs q L k).2 ((iterPairs q L k).1 - 4) =
        ((iterPairs q L k).2 4 +
          carry (iterPairs q L k).2 ((iterPairs q L k).1 - 5)) / 10 ∧
      (carry (iterPairs q L k).2 (iterPairs q L k).1 = 0 →
        (iterPairs q L (k + 1)).2 4 =
          ((iterPairs q L k).2 4 +
            ((iterPairs q L k).2 3 + carry (iterPairs q L k).2 3) / 10) % 10 +
          ((iterPairs q L k).2 4 +
            carry (iterPairs q L k).2 ((iterPairs q L k).1 - 5)) % 10) ∧
      (carry (iterPairs q L k).2 (iterPairs q L k).1 = 1 →
        (iterPairs q L (k + 1)).2 4 =
          ((iterPairs q L k).2 4 +
            ((iterPairs q L k).2 3 + carry (iterPairs q L k).2 3) / 10) % 10 +
          ((iterPairs q L k).2 3 +
            carry (iterPairs q L k).2 ((iterPairs q L k).1 - 4)) % 10) := by
  have hinit := initial_width q L ha hL h0 h1 h2
  intro k
  let W := (iterPairs q L k).1
  let r := (iterPairs q L k).2
  have hak : Admissible W r := CarryHistory.iterPairs_admissible q L k ha
  have hpotential := DecimalWidthGrowth.width_lower_potential q L k ha
  rw [h0] at hpotential
  simp only [DecimalWidthGrowth.lowerPotential] at hpotential
  have hw : 6 ≤ W := by dsimp only [W]; omega
  have h4 : 4 < W := by omega
  have h3 : 3 < W := by omega
  have hsub4 : W - 1 - 4 = W - 5 := by omega
  have hsub3 : W - 1 - 3 = W - 4 := by omega
  have hdelayidx : W - (3 + 1) = W - 4 := by omega
  have hsym := hak.2.2.2.1
  have hbounded := carry_bounded r W hak.2.2.1
  have hlow : carry r 4 = (r 3 + carry r 3) / 10 := rfl
  refine ⟨hw, hak.2.2.1 4 h4, hbounded 3 (by omega),
    hbounded 4 (by omega), hbounded (W - 4) (by omega),
    hbounded (W - 5) (by omega), hlow, ?_, ?_, ?_⟩
  · have h := (folded_carry_transition r W 4 h4 hsym).2
    simpa only [hsub4] using h
  · intro hc
    change nextColumns r W 4 =
      (r 4 + (r 3 + carry r 3) / 10) % 10 +
      (r 4 + carry r (W - 5)) % 10
    have h := folded_emission_no_overflow r W 4 h4 hsym hc
    simpa only [hsub4, hlow] using h
  · intro hc
    change nextColumns r W 4 =
      (r 4 + (r 3 + carry r 3) / 10) % 10 +
      (r 3 + carry r (W - 4)) % 10
    have hd := folded_delay_update r W 3 h3 hsym
    have hd' : extended r W (W - 4) =
        (r 3 + carry r (W - 4)) % 10 := by
      simpa only [hdelayidx, hsub3] using hd
    have h := folded_emission_overflow r W 4 h4 hc
    simpa only [hlow, hd'] using h

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical.physical_fifth_history
