import P196.Direct196Nongrowth.Earlier000NineFollowingFourth

/-! SOURCE_ONLY_UNCOMPILED.
The SAME terminal100 G3=9 row has ordinary E/B carry4 equal to zero
under the original D2 bound. Existing bad-value theorems then exclude
G4=8,12,17 under the genuine global D4 bound. No head is translated. -/
namespace P196.Direct196Nongrowth.TerminalNineGlobalFifth
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthScalar
open P196.Direct196Nongrowth.TerminalTenNineNineFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineFollowingFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def NineOrdinaryFourth (g : Nat → Nat) (N : Nat) : Prop :=
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  carry g 4 = 1 ∧ carry e 4 = 0 ∧ carry b 4 = 0

private theorem active_indices (N : Nat) (hN : 5 ≤ N) :
    1 < N ∧ 2 < N ∧ 3 < N ∧ 4 < N ∧
    0 < N + 1 ∧ 1 < N + 1 ∧ 2 < N + 1 ∧ 3 < N + 1 ∧ 4 < N + 1 ∧
    N + 1 - 3 = N - 2 ∧ N + 1 - 4 = N - 3 ∧
    N - 4 + 1 = N - 3 := by omega

private theorem nine_remainder (a : Nat) (ha : a ≤ 1) :
    (9 + a) % 10 = 9 - 9 * a := by
  rcases bit_cases a ha with rfl | rfl <;> decide

private theorem ten_remainder (a : Nat) (ha : a ≤ 1) :
    (10 + a) % 10 = a := by omega

private theorem small_flat_sum (a x b : Nat) (ha : a ≤ 1) (hx : x ≤ 1)
    (hb : b = a % 10 + (a + x) % 10) : b ≤ 3 := by omega

private theorem zero_flat_bound (x b : Nat) (_hx : x ≤ 1)
    (hb : b = 0 % 10 + (0 + x) % 10) : b ≤ 9 := by omega

private theorem coefficient_low_carry
    (a : Nat → Nat) (i : Nat) (ha : a i ≤ 9) (hc : carry a i = 0) :
    carry a (i + 1) = 0 := by
  change (a i + carry a i) / 10 = 0
  rw [hc, Nat.add_zero]
  exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt ha (by decide : 9 < 10))

/-- Preserve the complete original coordinate map while exposing the SAME
ordinary carries required by the existing generic bad-value chain. -/
theorem physical_terminal_nine_ordinary_fourth
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    TerminalFourthMap g N ∧ NineOrdinaryFourth g N := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let rawD := nextColumns b (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  have hMap := physical_terminal100_ten_nine_nine_fourth_map
    g N hg (Nat.le_trans (by decide : 4 ≤ 5) hN) hg0 hg1 hg2 hcG hcE hcB
  obtain ⟨h1N, h2N, h3N, _h4N, h0Next, h1Next, h2Next, h3Next,
    _h4Next, hNext3, _hNext4, _hSub4⟩ := active_indices N hN
  have hLowG1 : carry g 1 = 1 := by
    change (g 0 + 0) / 10 = 1
    rw [hg0]
  have hLowG2 : carry g 2 = 1 := by rw [carry, hg1, hLowG1]
  have hLowG3 : carry g 3 = 1 := by rw [carry, hg2, hLowG2]
  have hLowG4 : carry g 4 = 1 := by rw [carry, hg3, hLowG3]
  have hBit : carry g (N - 4) ≤ 1 :=
    carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4)
  have hBackG3 : carry g (N - 3) = carry g (N - 4) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg3, nine_bit _ hBit] using
      (folded_carry_transition g N 3 h3N hg.2.2.2.1).2
  have hBackG2 : carry g (N - 2) = carry g (N - 4) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg2, hBackG3, nine_bit _ hBit] using
      (folded_carry_transition g N 2 h2N hg.2.2.2.1).2
  have hBackG1 : carry g (N - 1) = carry g (N - 4) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg1, hBackG2, nine_bit _ hBit] using
      (folded_carry_transition g N 1 h1N hg.2.2.2.1).2
  have hE0 : e 0 = 1 := by
    have h := next_column_overflow_outer g N hg.1 hcG
    change e 0 + 10 * carry g 1 = g 0 + 1 at h
    have hSmall : e 0 + 10 = 11 := by
      simpa only [hLowG1, hg0, Nat.mul_one, Nat.reduceAdd] using h
    exact Nat.add_right_cancel (show e 0 + 10 = 1 + 10 from hSmall)
  have hDelay0 : extended g N (N - 1) = carry g (N - 4) := by
    simpa only [Nat.sub_zero, hg0, hBackG1, ten_remainder _ hBit] using
      folded_delay_update g N 0 hg.1 hg.2.2.2.1
  have hDelay1 : extended g N (N - 2) = 9 - 9 * carry g (N - 4) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg1, hBackG2, nine_remainder _ hBit] using
      folded_delay_update g N 1 h1N hg.2.2.2.1
  have hDelay2 : extended g N (N - 3) = 9 - 9 * carry g (N - 4) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg2, hBackG3, nine_remainder _ hBit] using
      folded_delay_update g N 2 h2N hg.2.2.2.1
  have hE1 : e 1 = carry g (N - 4) := by
    simpa only [hg1, hLowG1, hDelay0, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using
      folded_emission_overflow g N 1 h1N hcG
  have hE2 : e 2 = 9 - 9 * carry g (N - 4) := by
    simpa only [hg2, hLowG2, hDelay1, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using
      folded_emission_overflow g N 2 h2N hcG
  have hE3 : e 3 = 9 - 9 * carry g (N - 4) := by
    simpa only [hg3, hLowG3, hDelay2, Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] using
      folded_emission_overflow g N 3 h3N hcG
  have hE1Bound : e 1 ≤ 1 := hE1.symm ▸ hBit
  have hE2Bound : e 2 ≤ 9 := hE2.symm ▸ Nat.sub_le 9 (9 * carry g (N - 4))
  have hE3Bound : e 3 ≤ 9 := hE3.symm ▸ Nat.sub_le 9 (9 * carry g (N - 4))
  have hLowE0 : carry e 0 = 0 := rfl
  have hLowE1 : carry e 1 = 0 := by
    change (e 0 + 0) / 10 = 0
    rw [hE0]
  have hLowE2 : carry e 2 = 0 := coefficient_low_carry e 1
    (Nat.le_trans hE1Bound (by decide : 1 ≤ 9)) hLowE1
  have hLowE3 : carry e 3 = 0 := coefficient_low_carry e 2 hE2Bound hLowE2
  have hLowE4 : carry e 4 = 0 := coefficient_low_carry e 3 hE3Bound hLowE3
  have hB0 : b 0 = 1 % 10 + (1 + carry e N) % 10 := by
    simpa only [Nat.sub_zero, Nat.add_sub_cancel, hE0, hLowE0, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 0 h0Next he.2.2.2.1 hEFlat
  have hB0Bound : b 0 ≤ 3 := small_flat_sum 1 (carry e N) (b 0)
    (by decide : 1 ≤ 1)
    (carry_bounded e (N + 1) he.2.2.1 N (Nat.le_succ N)) hB0
  have hB1 : b 1 = e 1 % 10 + (e 1 + carry e (N - 1)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE1, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 1 h1Next he.2.2.2.1 hEFlat
  have hB1Bound : b 1 ≤ 3 := small_flat_sum (e 1) (carry e (N - 1)) (b 1)
    hE1Bound (carry_bounded e (N + 1) he.2.2.1 (N - 1)
      (Nat.le_trans (Nat.sub_le N 1) (Nat.le_succ N))) hB1
  have hB2 : b 2 = e 2 % 10 + (e 2 + carry e (N - 2)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE2, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 2 h2Next he.2.2.2.1 hEFlat
  have hB3 : b 3 = e 3 % 10 + (e 3 + carry e (N - 3)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE3, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 3 h3Next he.2.2.2.1 hEFlat
  have hYBit : carry e (N - 3) ≤ 1 :=
    carry_bounded e (N + 1) he.2.2.1 (N - 3)
      (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))
  have hZBit : carry b (N - 3) ≤ 1 :=
    carry_bounded b (N + 1) hb.2.2.1 (N - 3)
      (Nat.le_trans (Nat.sub_le N 3) (Nat.le_succ N))
  have hPair : terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3)) = (rawD 2, rawD 3) := hMap.2
  have hFirst := congrArg (fun p : Nat × Nat => p.1) hPair
  have hD2Raw : rawD 2 ≤ 9 := hD2
  have hMappedLow : (terminalFourthValues (g 3) (carry g (N - 4))
      (carry e (N - 3)) (carry b (N - 3))).1 ≤ 9 := Nat.le_trans (Nat.le_of_eq hFirst) hD2Raw
  have hOuter : carry g (N - 4) = 0 →
      carry e (N - 3) = 1 ∧ carry b (N - 3) = 1 := by
    intro hZero
    have hLow : (terminalFourthValues 9 0
        (carry e (N - 3)) (carry b (N - 3))).1 ≤ 9 := by
      simpa only [hg3, hZero] using hMappedLow
    exact terminal_nine_zero_reverse_ports _ _ hYBit hZBit hLow
  have hEBack3 : carry e (N - 2) = (e 3 + carry e (N - 3)) / 10 := by
    simpa only [hNext3, Nat.add_sub_cancel] using
      (folded_carry_transition e (N + 1) 3 h3Next he.2.2.2.1).2
  have hB23Bound : b 2 ≤ 9 ∧ b 3 ≤ 9 := by
    rcases bit_cases (carry g (N - 4)) hBit with hZero | hOne
    · have hE2Nine : e 2 = 9 := by
        simpa only [hZero, Nat.mul_zero, Nat.sub_zero] using hE2
      have hE3Nine : e 3 = 9 := by
        simpa only [hZero, Nat.mul_zero, Nat.sub_zero] using hE3
      have hEBack4 : carry e (N - 3) = 1 := (hOuter hZero).1
      have hEBack3One : carry e (N - 2) = 1 := by
        simpa only [hE3Nine, hEBack4, Nat.reduceAdd, Nat.reduceDiv] using hEBack3
      have hB2Nine : b 2 = 9 := by
        simpa only [hE2Nine, hEBack3One, Nat.reduceAdd, Nat.reduceMod] using hB2
      have hB3Nine : b 3 = 9 := by
        simpa only [hE3Nine, hEBack4, Nat.reduceAdd, Nat.reduceMod] using hB3
      exact ⟨hB2Nine.symm ▸ Nat.le_refl 9, hB3Nine.symm ▸ Nat.le_refl 9⟩
    · have hE2Zero : e 2 = 0 := by
        simpa only [hOne, Nat.mul_one, Nat.sub_self] using hE2
      have hE3Zero : e 3 = 0 := by
        simpa only [hOne, Nat.mul_one, Nat.sub_self] using hE3
      have hB2Zero : b 2 = 0 % 10 + (0 + carry e (N - 2)) % 10 := by
        simpa only [hE2Zero] using hB2
      have hB3Zero : b 3 = 0 % 10 + (0 + carry e (N - 3)) % 10 := by
        simpa only [hE3Zero] using hB3
      exact ⟨zero_flat_bound _ _
        (carry_bounded e (N + 1) he.2.2.1 (N - 2)
          (Nat.le_trans (Nat.sub_le N 2) (Nat.le_succ N))) hB2Zero,
        zero_flat_bound _ _ hYBit hB3Zero⟩
  have hLowB1 : carry b 1 = 0 := coefficient_low_carry b 0
    (Nat.le_trans hB0Bound (by decide : 3 ≤ 9)) rfl
  have hLowB2 : carry b 2 = 0 := coefficient_low_carry b 1
    (Nat.le_trans hB1Bound (by decide : 3 ≤ 9)) hLowB1
  have hLowB3 : carry b 3 = 0 := coefficient_low_carry b 2 hB23Bound.1 hLowB2
  have hLowB4 : carry b 4 = 0 := coefficient_low_carry b 3 hB23Bound.2 hLowB3
  exact ⟨hMap, hLowG4, hLowE4, hLowB4⟩

private theorem low_excludes_twelve (d : Nat) (hLow : d ≤ 9) (hHigh : 12 ≤ d) :
    False := by omega

/-- Retain the complete original next-column lower bound. The genuine
global fourth-column low bound excludes three further values on SAME G. -/
theorem physical_terminal_nine_fifth_restrictions
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 5 ≤ N)
    (hg0 : g 0 = 10) (hg1 : g 1 = 9) (hg2 : g 2 = 9) (hg3 : g 3 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD2 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    (TerminalFourthMap g N ∧ 4 ≤ g 4) ∧ NineOrdinaryFourth g N ∧
    g 4 ≠ 8 ∧ g 4 ≠ 12 ∧ g 4 ≠ 17 := by
  have hOld := physical_terminal_nine_next_ge_four
    g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD2
  have hPorts := (physical_terminal_nine_ordinary_fourth
    g N hg hN hg0 hg1 hg2 hg3 hcG hcE hcB hD2).2
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  let rawD := nextColumns b (N + 1)
  have hLowG4 : carry g 4 = 1 := hPorts.1
  have hLowE4 : carry e 4 = 0 := hPorts.2.1
  have hLowB4 : carry b 4 = 0 := hPorts.2.2
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨_h1N, _h2N, h3N, h4N, _h0Next, _h1Next, _h2Next, _h3Next,
    h4Next, _hNext3, hNext4, hSub4⟩ := active_indices N hN
  have hBackGBit := carry_bounded g N hg.2.2.1 (N - 4) (Nat.sub_le N 4)
  have hBackG3 : carry g (N - 3) = carry g (N - 4) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hg3, nine_bit _ hBackGBit] using
      (folded_carry_transition g N 3 h3N hg.2.2.2.1).2
  have hReverseG4 : carry g (N - 4) = (g 4 + carry g (N - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
  have hLowG5 : carry g 5 = (g 4 + 1) / 10 := by
    change (g 4 + carry g 4) / 10 = (g 4 + 1) / 10
    rw [hLowG4]
  have hEmitE4 := next_column_overflow_interior g N 4 (by decide : 0 < 4)
    h4N hg.2.2.2.1 hcG
  change e 4 + 10 * (carry g 5 + carry g (N - 4 + 1)) =
    g 4 + g 3 + carry g 4 + carry g (N - 4) at hEmitE4
  have hEBalance : e 4 + 10 * ((g 4 + 1) / 10 + carry g (N - 4)) =
      g 4 + 10 + carry g (N - 4) := by
    simpa only [hSub4, hBackG3, hLowG5, hg3, hLowG4,
      Nat.add_assoc (g 4) 9 1, Nat.reduceAdd] using hEmitE4
  have hLowE5 : carry e 5 = e 4 / 10 := by
    change (e 4 + carry e 4) / 10 = e 4 / 10
    rw [hLowE4, Nat.add_zero]
  have hLowB5 : carry b 5 = b 4 / 10 := by
    change (b 4 + carry b 4) / 10 = b 4 / 10
    rw [hLowB4, Nat.add_zero]
  have hReverseE4 : carry e (N - 3) = (e 4 + carry e (N - 4)) / 10 := by
    simpa only [hNext4, Nat.add_sub_cancel] using
      (folded_carry_transition e (N + 1) 4 h4Next he.2.2.2.1).2
  have hReverseB4 : carry b (N - 3) = (b 4 + carry b (N - 4)) / 10 := by
    simpa only [hNext4, Nat.add_sub_cancel] using
      (folded_carry_transition b (N + 1) 4 h4Next hb.2.2.2.1).2
  have hEmitB4 := next_column_no_overflow e (N + 1) 4 h4Next he.2.2.2.1 hEFlat
  change b 4 + 10 * (carry e 5 + carry e (N + 1 - 4)) =
    2 * e 4 + carry e 4 + carry e (N + 1 - 1 - 4) at hEmitB4
  have hBBalance : b 4 + 10 * (e 4 / 10 + (e 4 + carry e (N - 4)) / 10) =
      2 * e 4 + carry e (N - 4) := by
    simpa only [hNext4, Nat.add_sub_cancel, hLowE5, hReverseE4,
      hLowE4, Nat.add_zero] using hEmitB4
  have hEmitD4 := next_column_no_overflow b (N + 1) 4 h4Next hb.2.2.2.1 hBFlat
  change rawD 4 + 10 * (carry b 5 + carry b (N + 1 - 4)) =
    2 * b 4 + carry b 4 + carry b (N + 1 - 1 - 4) at hEmitD4
  have hDBalance : rawD 4 + 10 * (b 4 / 10 + (b 4 + carry b (N - 4)) / 10) =
      2 * b 4 + carry b (N - 4) := by
    simpa only [hNext4, Nat.add_sub_cancel, hLowB5, hReverseB4,
      hLowB4, Nat.add_zero] using hEmitD4
  have hForbidden : ¬ (g 4 = 3 ∨ g 4 = 8 ∨ g 4 = 12 ∨ g 4 = 17) := by
    intro hBad
    have hEBad := growing_bad_values (g 4) (e 4) (carry g (N - 4))
      (carry g (N - 5))
      (carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5))
      hReverseG4 hEBalance hBad
    have hDHigh := two_flat_bad_values (e 4) (b 4) (rawD 4)
      (carry e (N - 4)) (carry b (N - 4))
      (carry_bounded e (N + 1) he.2.2.1 (N - 4)
        (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
      (carry_bounded b (N + 1) hb.2.2.1 (N - 4)
        (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
      hEBad hBBalance hDBalance
    exact low_excludes_twelve (rawD 4) hD4 hDHigh
  exact ⟨hOld, hPorts,
    fun h => hForbidden (Or.inr (Or.inl h)),
    fun h => hForbidden (Or.inr (Or.inr (Or.inl h))),
    fun h => hForbidden (Or.inr (Or.inr (Or.inr h)))⟩

#print axioms physical_terminal_nine_ordinary_fourth
#print axioms physical_terminal_nine_fifth_restrictions
end P196.Direct196Nongrowth.TerminalNineGlobalFifth
