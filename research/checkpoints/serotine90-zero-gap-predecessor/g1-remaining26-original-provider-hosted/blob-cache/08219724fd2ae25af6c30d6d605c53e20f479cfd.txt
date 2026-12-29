import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-! SOURCE_ONLY_UNCOMPILED.
A SAME growing G with columns2..5=(9,10,4,9), followed by two flat
steps and a low final column5, supplies the opposite nine-tail state
at the original index5. No shifted head or selected predecessor is used. -/
namespace P196.Direct196Nongrowth.TerminalTenFourNineObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.GrowingZeroLowNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem terminal_seed_core
    (h y z b d : Nat) (hh : h ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : b = 6 + 2 * h + y)
    (hD : d = (b + 1) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) : h = 1 ∧ y = 1 := by
  have hB6 : 6 ≤ b := by omega
  have hB9 : b ≤ 9 := by omega
  by_cases hNine : b = 9
  · omega
  · have hB8 : b ≤ 8 := by omega
    have hM1 : (b + 1) % 10 = b + 1 := Nat.mod_eq_of_lt (by omega)
    have hM2 : (b + z) % 10 = b + z := Nat.mod_eq_of_lt (by omega)
    rw [hM1, hM2] at hD
    omega

theorem ten_four_nine_terminal_seed
    (h y z b d : Nat) (hh : h ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : b = 6 + 2 * h + y)
    (hD : d = (b + 1) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) : h = 1 ∧ y = 1 := by
  exact terminal_seed_core h y z b d hh hy hz hB hD hLow

private theorem indices (N : Nat) (hN : 6 ≤ N) :
    2 < N ∧ 3 < N ∧ 4 < N ∧ 5 < N ∧
    3 ≤ N ∧ 3 ≤ N + 1 ∧ 4 ≤ N + 1 ∧
    3 < N + 1 ∧ 4 < N + 1 ∧ 5 < N + 1 := by omega

private theorem four_reverse_zero (x : Nat) (hx : x ≤ 1) :
    (4 + x) / 10 = 0 := by omega

private theorem ten_low_one (x : Nat) (hx : x ≤ 1) :
    (10 + x) / 10 = 1 := by omega

private theorem ten_mod_bit (x : Nat) (hx : x ≤ 1) :
    (10 + x) % 10 = x := by omega

private theorem two_bits_low_zero (a x : Nat) (ha : a ≤ 1) (hx : x ≤ 1) :
    (a + x) / 10 = 0 := by omega

private theorem four_mod_bit (x : Nat) (hx : x ≤ 1) :
    (4 + x) % 10 = 4 + x := by omega

private theorem thirteen_reverse_one (h y : Nat) (hh : h ≤ 1) (hy : y ≤ 1) :
    (13 + h + y) / 10 = 1 := by omega

private theorem thirteen_flat_value (h y : Nat) (hh : h ≤ 1) (hy : y ≤ 1) :
    (13 + h) % 10 + (13 + h + y) % 10 = 6 + 2 * h + y := by omega

private theorem eleven_low_one (x : Nat) (hx : x ≤ 1) :
    (11 + x) / 10 = 1 := by omega

private theorem nine_reverse_one (x : Nat) (hx : x ≤ 1)
    (h : 1 = (9 + x) / 10) : x = 1 := by omega

theorem physical_ten_four_nine_terminal_impossible
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 4) (hG5 : g 5 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 ≤ 9) :
    False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h2N, h3N, h4N, h5N, h3Le, h3ELe, h4BLe,
    _h3E, h4E, h5E⟩ := indices N hN
  have hGL3Bound := carry_bounded g N hg.2.2.1 3 h3Le
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hEB6Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBB6Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hGB4 : carry g (N - 4) = 0 := by
    have h : carry g (N - 4) = (4 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    exact h.trans (four_reverse_zero _ hGB5Bound)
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
  have hGL6 : carry g 6 = 0 := by
    change (g 5 + carry g 5) / 10 = 0
    simp only [hG5, hGL5, Nat.add_zero, Nat.reduceDiv]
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
  have hE4 : e 4 = 5 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hEL5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    simp only [hE4, hEL4, Nat.add_zero, Nat.reduceDiv]
  have hDelay5 : extended g N (N - 5) = 4 + carry g (N - 5) := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4, four_mod_bit _ hGB5Bound] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hE5 : e 5 = 13 + carry g (N - 5) := by
    simpa only [hG5, hGL5, hDelay5, Nat.add_zero, Nat.reduceMod,
      ← Nat.add_assoc, Nat.reduceAdd] using
      folded_emission_overflow g N 5 h5N hcG
  have hEB5 : carry e ((N + 1) - 5) = 1 := by
    have h : carry e ((N + 1) - 5) =
        (13 + carry g (N - 5) + carry e ((N + 1) - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hE5] using
        (folded_carry_transition e (N + 1) 5 h5E he.2.2.2.1).2
    exact h.trans (thirteen_reverse_one _ _ hGB5Bound hEB6Bound)
  have hB4 : b 4 = 11 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4, hEB5,
      Nat.add_zero, Nat.reduceMod] using
      folded_emission_no_overflow e (N + 1) 4 h4E he.2.2.2.1 hEFlat
  have hBL5 : carry b 5 = 1 := by
    change (b 4 + carry b 4) / 10 = 1
    rw [hB4]
    exact eleven_low_one _ (carry_bounded b (N + 1) hb.2.2.1 4 h4BLe)
  have hB5 : b 5 = 6 + 2 * carry g (N - 5) + carry e ((N + 1) - 6) := by
    have h : b 5 = (13 + carry g (N - 5)) % 10 +
        (13 + carry g (N - 5) + carry e ((N + 1) - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hE5, hEL5, Nat.add_zero] using
        folded_emission_no_overflow e (N + 1) 5 h5E he.2.2.2.1 hEFlat
    exact h.trans (thirteen_flat_value _ _ hGB5Bound hEB6Bound)
  have hD5Emit : nextColumns b (N + 1) 5 =
      (b 5 + 1) % 10 + (b 5 + carry b ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL5] using
      folded_emission_no_overflow b (N + 1) 5 h5E hb.2.2.2.1 hBFlat
  have hSeed := ten_four_nine_terminal_seed
    (carry g (N - 5)) (carry e ((N + 1) - 6)) (carry b ((N + 1) - 6))
    (b 5) (nextColumns b (N + 1) 5) hGB5Bound hEB6Bound hBB6Bound hB5 hD5Emit hD5
  have hGB6 : carry g (N - 6) = 1 := by
    apply nine_reverse_one _ hGB6Bound
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hSeed.1] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  exact growing_zero_low_nine_tail_impossible g e N (N + 1) 5 hg he rfl h5N hcG
    (fun _ _ => rfl) hG5 hGL6 hGB6 hSeed.2

#print axioms ten_four_nine_terminal_seed
#print axioms physical_ten_four_nine_terminal_impossible
end P196.Direct196Nongrowth.TerminalTenFourNineObstruction
