import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
The supplied growing G followed by two flat rows has G2/G3/G4=9/10/12.
A low final column4 forces both actual terminal reverse5 carries to one.
The original column5 maps then force E5=9, reverseE6=1 and G5=6 or15.
This physical statement has no palindrome or actual-orbit premise. -/
namespace P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem four_low_core
    (y z b d : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : b = 8 + y)
    (hD : d = b % 10 + (b + z) % 10) (hLow : d ≤ 9) :
    y = 1 ∧ z = 1 ∧ b = 9 := by
  have hY : y = 1 := by
    by_cases hZero : y = 0
    · have hB8 : b = 8 := by omega
      have hRem : (8 + z) % 10 = 8 + z := Nat.mod_eq_of_lt (by omega)
      rw [hB8, hRem] at hD
      simp only [Nat.reduceMod] at hD
      omega
    · omega
  have hB9 : b = 9 := by omega
  have hZ : z = 1 := by
    by_cases hZero : z = 0
    · simp only [hB9, hZero, Nat.add_zero, Nat.reduceMod] at hD
      omega
    · omega
  exact ⟨hY, hZ, hB9⟩

theorem four_low_terminal_carries
    (y z b d : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : b = 8 + y)
    (hD : d = b % 10 + (b + z) % 10) (hLow : d ≤ 9) :
    y = 1 ∧ z = 1 ∧ b = 9 := by
  exact four_low_core y z b d hy hz hB hD hLow

private theorem sixth_ports_core
    (a x A e z b w : Nat)
    (ha : a ≤ 18) (hx : x ≤ 1) (hA : A ≤ 1)
    (hz : z ≤ 1) (hw : w ≤ 1)
    (hBackA : A = (a + x) / 10)
    (hE : e = (a + 1) % 10 + (2 + A))
    (hBackE : 1 = (e + z) / 10)
    (hB : b = e % 10 + (e + z) % 10)
    (hBackB : 1 = (b + w) / 10) :
    e = 9 ∧ z = 1 ∧ (a = 6 ∨ a = 15) := by
  have hDigit : (a + 1) % 10 ≤ 9 := by omega
  have hE12 : e ≤ 12 := by omega
  have hE9 : 9 ≤ e := by omega
  have hB9 : 9 ≤ b := by omega
  have hENine : e = 9 := by
    by_cases hLow : e ≤ 9
    · omega
    · have hE10 : 10 ≤ e := by omega
      have hM1 : e % 10 = e - 10 := by omega
      have hM2 : (e + z) % 10 = e + z - 10 := by omega
      rw [hM1, hM2] at hB
      omega
  have hZ : z = 1 := by omega
  have hCases : a = 6 ∨ a = 15 := by
    by_cases hZero : A = 0
    · left
      have hA9 : a ≤ 9 := by omega
      omega
    · right
      have hOne : A = 1 := by omega
      have hA9 : 9 ≤ a := by omega
      omega
  exact ⟨hENine, hZ, hCases⟩

theorem ten_twelve_sixth_terminal_ports
    (a x A e z b w : Nat)
    (ha : a ≤ 18) (hx : x ≤ 1) (hA : A ≤ 1)
    (hz : z ≤ 1) (hw : w ≤ 1)
    (hBackA : A = (a + x) / 10)
    (hE : e = (a + 1) % 10 + (2 + A))
    (hBackE : 1 = (e + z) / 10)
    (hB : b = e % 10 + (e + z) % 10)
    (hBackB : 1 = (b + w) / 10) :
    e = 9 ∧ z = 1 ∧ (a = 6 ∨ a = 15) := by
  exact sixth_ports_core a x A e z b w ha hx hA hz hw
    hBackA hE hBackE hB hBackB

private theorem indices (N : Nat) (hN : 6 ≤ N) :
    2 < N ∧ 3 < N ∧ 4 < N ∧ 5 < N ∧
    3 ≤ N ∧ 3 ≤ N + 1 ∧ 3 < N + 1 ∧
    4 < N + 1 ∧ 5 < N + 1 := by omega

private theorem twelve_reverse_one (x : Nat) (hx : x ≤ 1) :
    (12 + x) / 10 = 1 := by omega

private theorem ten_low_one (x : Nat) (hx : x ≤ 1) :
    (10 + x) / 10 = 1 := by omega

private theorem ten_mod_bit (x : Nat) (hx : x ≤ 1) :
    (10 + x) % 10 = x := by omega

private theorem twelve_mod_bit (x : Nat) (hx : x ≤ 1) :
    (12 + x) % 10 = 2 + x := by omega

private theorem two_bits_low_zero (a x : Nat) (ha : a ≤ 1) (hx : x ≤ 1) :
    (a + x) / 10 = 0 := by omega

private theorem two_bit_flat_upper (a low back : Nat)
    (ha : a ≤ 1) (hlow : low ≤ 1) (hback : back ≤ 1) :
    (a + low) % 10 + (a + back) % 10 ≤ 4 := by omega

private theorem four_bit_low_zero (a x : Nat) (ha : a ≤ 4) (hx : x ≤ 1) :
    (a + x) / 10 = 0 := by omega

private theorem four_flat_value (y : Nat) (hy : y ≤ 1) :
    4 % 10 + (4 + y) % 10 = 8 + y := by omega

theorem physical_ten_twelve_sixth_terminal_ports
    (g : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 6 ≤ N)
    (hG2 : g 2 = 9) (hG3 : g 3 = 10) (hG4 : g 4 = 12)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD4 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 4 ≤ 9) :
    let e := nextColumns g N
    let b := nextColumns e (N + 1)
    carry g (N - 4) = 1 ∧ carry g 5 = 1 ∧
    e 4 = 4 ∧ carry e 4 = 0 ∧ carry b 4 = 0 ∧
    carry e ((N + 1) - 5) = 1 ∧ carry b ((N + 1) - 5) = 1 ∧
    e 5 = 9 ∧ carry e ((N + 1) - 6) = 1 ∧
    (g 5 = 6 ∨ g 5 = 15) := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨h2N, h3N, h4N, h5N, h3Le, h3ELe, h3E, h4E, h5E⟩ := indices N hN
  have hGL3Bound := carry_bounded g N hg.2.2.1 3 h3Le
  have hGB5Bound := carry_bounded g N hg.2.2.1 (N - 5) (Nat.sub_le N 5)
  have hGB6Bound := carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6)
  have hEL3Bound := carry_bounded e (N + 1) he.2.2.1 3 h3ELe
  have hEB4Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 4) (Nat.sub_le (N + 1) 4)
  have hEB5Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hEB6Bound := carry_bounded e (N + 1) he.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hBL3Bound := carry_bounded b (N + 1) hb.2.2.1 3 h3ELe
  have hBB5Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 5) (Nat.sub_le (N + 1) 5)
  have hBB6Bound := carry_bounded b (N + 1) hb.2.2.1
    ((N + 1) - 6) (Nat.sub_le (N + 1) 6)
  have hGB4 : carry g (N - 4) = 1 := by
    have h : carry g (N - 4) = (12 + carry g (N - 5)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        (folded_carry_transition g N 4 h4N hg.2.2.2.1).2
    exact h.trans (twelve_reverse_one _ hGB5Bound)
  have hGB3 : carry g (N - 3) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4, Nat.reduceDiv] using
      (folded_carry_transition g N 3 h3N hg.2.2.2.1).2
  have hGL4 : carry g 4 = 1 := by
    change (g 3 + carry g 3) / 10 = 1
    rw [hG3]
    exact ten_low_one _ hGL3Bound
  have hGL5 : carry g 5 = 1 := by
    change (g 4 + carry g 4) / 10 = 1
    simp only [hG4, hGL4, Nat.reduceAdd, Nat.reduceDiv]
  have hDelay3 : extended g N (N - 3) = 0 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG2, hGB3, Nat.reduceMod] using
      folded_delay_update g N 2 h2N hg.2.2.2.1
  have hE3 : e 3 = carry g 3 := by
    simpa only [hG3, hDelay3, ten_mod_bit _ hGL3Bound, Nat.add_zero] using
      folded_emission_overflow g N 3 h3N hcG
  have hEL4 : carry e 4 = 0 := by
    change (e 3 + carry e 3) / 10 = 0
    exact two_bits_low_zero _ _ (hE3.symm ▸ hGL3Bound) hEL3Bound
  have hB3 : b 3 ≤ 4 := by
    have h : b 3 = (e 3 + carry e 3) % 10 +
        (e 3 + carry e ((N + 1) - 4)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        folded_emission_no_overflow e (N + 1) 3 h3E he.2.2.2.1 hEFlat
    rw [h]
    exact two_bit_flat_upper _ _ _ (hE3.symm ▸ hGL3Bound) hEL3Bound hEB4Bound
  have hBL4 : carry b 4 = 0 := by
    change (b 3 + carry b 3) / 10 = 0
    exact four_bit_low_zero _ _ hB3 hBL3Bound
  have hDelay4 : extended g N (N - 4) = 1 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG3, hGB4, Nat.reduceMod] using
      folded_delay_update g N 3 h3N hg.2.2.2.1
  have hE4 : e 4 = 4 := by
    simpa only [hG4, hGL4, hDelay4, Nat.reduceAdd, Nat.reduceMod] using
      folded_emission_overflow g N 4 h4N hcG
  have hEL5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    simp only [hE4, hEL4, Nat.add_zero, Nat.reduceDiv]
  have hB4 : b 4 = 8 + carry e ((N + 1) - 5) := by
    have h : b 4 = 4 % 10 + (4 + carry e ((N + 1) - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hE4, hEL4, Nat.add_zero] using
        folded_emission_no_overflow e (N + 1) 4 h4E he.2.2.2.1 hEFlat
    exact h.trans (four_flat_value _ hEB5Bound)
  have hD4Emit : nextColumns b (N + 1) 4 =
      b 4 % 10 + (b 4 + carry b ((N + 1) - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBL4, Nat.add_zero] using
      folded_emission_no_overflow b (N + 1) 4 h4E hb.2.2.2.1 hBFlat
  obtain ⟨hEB5, hBB5, _hB4Nine⟩ := four_low_terminal_carries
    (carry e ((N + 1) - 5)) (carry b ((N + 1) - 5))
    (b 4) (nextColumns b (N + 1) 4)
    hEB5Bound hBB5Bound hB4 hD4Emit hD4
  have hDelay5 : extended g N (N - 5) = 2 + carry g (N - 5) := by
    have h : extended g N (N - 5) = (12 + carry g (N - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
        folded_delay_update g N 4 h4N hg.2.2.2.1
    exact h.trans (twelve_mod_bit _ hGB5Bound)
  have hE5Emit : e 5 = (g 5 + 1) % 10 + (2 + carry g (N - 5)) := by
    simpa only [hGL5, hDelay5] using
      folded_emission_overflow g N 5 h5N hcG
  have hG5Back : carry g (N - 5) = (g 5 + carry g (N - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  have hE5Back : 1 = (e 5 + carry e ((N + 1) - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEB5] using
      (folded_carry_transition e (N + 1) 5 h5E he.2.2.2.1).2
  have hB5Emit : b 5 = e 5 % 10 +
      (e 5 + carry e ((N + 1) - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hEL5, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 5 h5E he.2.2.2.1 hEFlat
  have hB5Back : 1 = (b 5 + carry b ((N + 1) - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBB5] using
      (folded_carry_transition b (N + 1) 5 h5E hb.2.2.2.1).2
  have hPorts := ten_twelve_sixth_terminal_ports
    (g 5) (carry g (N - 6)) (carry g (N - 5)) (e 5)
    (carry e ((N + 1) - 6)) (b 5) (carry b ((N + 1) - 6))
    (hg.2.2.1 5 h5N) hGB6Bound hGB5Bound hEB6Bound hBB6Bound
    hG5Back hE5Emit hE5Back hB5Emit hB5Back
  exact ⟨hGB4, hGL5, hE4, hEL4, hBL4, hEB5, hBB5, hPorts⟩

#print axioms four_low_terminal_carries
#print axioms ten_twelve_sixth_terminal_ports
#print axioms physical_ten_twelve_sixth_terminal_ports
end P196.Direct196Nongrowth.TerminalTenTwelveSixthPorts
