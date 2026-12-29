import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
On the supplied growing G followed by two flat rows, columns2..4=(9,10,6)
and G5 in {16,17} force E5>=13. A low final column4 instead forces
the SAME reverse E5 carry to zero and hence E5<=9.
No palindrome or actual-orbit premise occurs in this physical module. -/
namespace P196.Direct196Nongrowth.TerminalTenSixHighObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem terminal_low_core
    (y low z b d : Nat) (hy : y ≤ 1) (hlow : low ≤ 1) (hz : z ≤ 1)
    (hB : b = 14 + y)
    (hD : d = (b + low) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) : y = 0 := by
  by_cases hZero : y = 0
  · exact hZero
  · have hOne : y = 1 := by omega
    have hFifteen : b = 15 := by omega
    have hM1 : (15 + low) % 10 = 5 + low := by omega
    have hM2 : (15 + z) % 10 = 5 + z := by omega
    rw [hFifteen, hM1, hM2] at hD
    omega

theorem ten_six_terminal_low_reverse_zero
    (y low z b d : Nat) (hy : y ≤ 1) (hlow : low ≤ 1) (hz : z ≤ 1)
    (hB : b = 14 + y)
    (hD : d = (b + low) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) : y = 0 := by
  exact terminal_low_core y low z b d hy hlow hz hB hD hLow

private theorem indices (N : Nat) (hN : 6 ≤ N) :
    2 < N ∧ 3 < N ∧ 4 < N ∧ 5 < N ∧
    3 ≤ N ∧ 3 ≤ N + 1 ∧ 4 ≤ N + 1 ∧
    4 < N + 1 ∧ 5 < N + 1 := by omega

private theorem six_reverse_zero (x : Nat) (hx : x ≤ 1) :
    (6 + x) / 10 = 0 := by omega

private theorem ten_low_one (x : Nat) (hx : x ≤ 1) :
    (10 + x) / 10 = 1 := by omega

private theorem ten_mod_bit (x : Nat) (hx : x ≤ 1) :
    (10 + x) % 10 = x := by omega

private theorem two_bits_low_zero (a x : Nat) (ha : a ≤ 1) (hx : x ≤ 1) :
    (a + x) / 10 = 0 := by omega

private theorem seven_flat_value (y : Nat) (hy : y ≤ 1) :
    7 % 10 + (7 + y) % 10 = 14 + y := by omega

private theorem high_reverse_one (a x : Nat) (ha : a = 16 ∨ a = 17)
    (hx : x ≤ 1) : (a + x) / 10 = 1 := by
  rcases ha with h16 | h17 <;> omega

private theorem high_mod_lower (a : Nat) (ha : a = 16 ∨ a = 17) :
    13 ≤ a % 10 + 7 := by
  rcases ha with h16 | h17 <;> omega

private theorem zero_reverse_upper (a x : Nat) (h : 0 = (a + x) / 10) :
    a ≤ 9 := by omega

private theorem incompatible_thirteen_nine (a : Nat) (hA : 13 ≤ a) (hB : a ≤ 9) :
    False := by omega

theorem physical_ten_six_high_terminal_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 6)
    (hG5 : g 5 = 16 ∨ g 5 = 17)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h2N, h3N, h4N, h5N, h3Le, h3ELe, h4BLe, h4E, h5E⟩ := indices N hN
  have hGL3Bound := carry_bounded g N hg.2.2.1 3 h3Le
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hEB5Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hBL4Bound := carry_bounded b (N + 1) hb.2.2.1 4 h4BLe
  have hBB5Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hGB4 : carry g (N - 4) = 0 := by
    have h : carry g (N - 4) = (6 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    exact h.trans (six_reverse_zero _ hGB5Bound)
  have hGB3 : carry g (N - 3) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4,
      Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition g N 3 h3N hg.2.2.2.1).2
  have hGL4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hG3]
    exact ten_low_one _ hGL3Bound
  have hGL5 : carry g 5 = 0 := by
    change (g 4 + carry g 4) / 10 = 0
    simp only [hG4, hGL4, Nat.reduceAdd, Nat.reduceDiv]
  have hDelay3 : extended g N (N - 3) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG2, hGB3, Nat.reduceMod] using
      folded_delay_update g N 2 h2N hg.2.2.2.1
  have hE3 : e 3 = carry g 3 := by
    simpa only [hG3, hDelay3, ten_mod_bit _ hGL3Bound, Nat.add_zero] using
      folded_emission_overflow g N 3 h3N hcG
  have hEL4 : carry e 4 = 0 := by
    change (e 3 + carry e 3) / 10 = 0
    exact two_bits_low_zero _ _ (hE3.symm ▸ hGL3Bound)
      (carry_bounded e (N + 1) he.2.2.1 3 h3ELe)
  have hDelay4 : extended g N (N - 4) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4,
      Nat.add_zero, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 7 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hB4 : b 4 = 14 + carry e ((N + 1) - 5) := by
    have h : b 4 = 7 % 10 + (7 + carry e ((N + 1) - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4, Nat.add_zero] using
        folded_emission_no_overflow e (N + 1) 4 h4E he.2.2.2.1 hEFlat
    exact h.trans (seven_flat_value _ hEB5Bound)
  have hD4Emit : nextColumns b (N + 1) 4 =
      (b 4 + carry b 4) % 10 + (b 4 + carry b ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_emission_no_overflow b (N + 1) 4 h4E hb.2.2.2.1 hBFlat
  have hEB5 : carry e ((N + 1) - 5) = 0 :=
    ten_six_terminal_low_reverse_zero
      (carry e ((N + 1) - 5)) (carry b 4) (carry b ((N + 1) - 5))
      (b 4) (nextColumns b (N + 1) 4)
      hEB5Bound hBL4Bound hBB5Bound hB4 hD4Emit hD4
  have hE5Upper : e 5 ≤ 9 := by
    apply zero_reverse_upper (e 5) (carry e ((N + 1) - 6))
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB5] using
      (folded_carry_transition e (N + 1) 5 h5E he.2.2.2.1).2
  have hGB5 : carry g (N - 5) = 1 := by
    have h : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
    exact h.trans (high_reverse_one _ _ hG5 hGB6Bound)
  have hDelay5 : extended g N (N - 5) = 7 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4, hGB5, Nat.reduceMod] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hE5 : e 5 = g 5 % 10 + 7 := by
    simpa only [hGL5, Nat.add_zero, hDelay5] using
      folded_emission_overflow g N 5 h5N hcG
  have hE5Lower : 13 ≤ e 5 := by
    rw [hE5]
    exact high_mod_lower _ hG5
  exact incompatible_thirteen_nine (e 5) hE5Lower hE5Upper

#print axioms ten_six_terminal_low_reverse_zero
#print axioms physical_ten_six_high_terminal_impossible
end P196.Direct196Nongrowth.TerminalTenSixHighObstruction
