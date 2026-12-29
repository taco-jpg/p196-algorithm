import P196.Direct196Nongrowth.Earlier000ElevenTwoSixthObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Reuse the SAME U4=12 -> U5>=8 supplier. G11/G4=3 forces G5=9.
The original global D5/D6 bounds then contradict the SAME terminal100
emissions. No new actual premise or generic inverse is introduced. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.TerminalElevenGlobalFifth
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem fifth_three_ports
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) (hCG : 23 = 2 * c + 1 + z) :
    a = 12 ∧ b = 5 ∧ c = 11 ∧ x = 0 ∧ y = 1 ∧ z = 0 := by omega

private theorem sixth_three_core
    (a b c g x y z : Nat)
    (ha : 8 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10) :
    a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ g = 9 := by
  have hCases : a = 8 ∨ a = 9 := by omega
  rcases hCases with rfl | rfl
  all_goals rcases bit_cases x hx with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hAB
  all_goals subst b
  all_goals rcases bit_cases y hy with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hBC
  all_goals subst c
  all_goals rcases bit_cases z hz with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hCG
  all_goals subst g
  all_goals simp_all

/-- The whole old fifth result is retained. Its conditional SAME U lower
bound is derived from the retained history by the actual consumer. -/
theorem physical_eleven_three_sixth
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hF : TenElevenFifthResult u L 11 3)
    (hLower : u 4 = 12 → 8 ≤ u 5) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 11 3 ∧ u 4 = 12 ∧
    u 5 = 9 ∧ v 5 = 9 ∧ r 5 = 9 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧
    carry r (L - 6) = 0 ∧ nextColumns r L 5 = 9 := by
  have hSaved := hF
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hBackU4, _hBackV4, _hBackR4,
    _hLowU4, _hLowV4, _hLowR4, hLowU5, hLowV5, _hRange,
    _hVBound, _hRBound, _hA, _hB, _hC, hAB4, hBC4, hCG4, _hTen, hEleven⟩ := hF
  have hLowR5 : carry r 5 = 1 := (hEleven rfl).2.2
  have hCG23 : 23 = 2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [hLowR5, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using hCG4
  obtain ⟨hU4, _hV4, _hR4, hBackU5, hBackV5, hBackR5⟩ :=
    fifth_three_ports (u 4) (v 4) (r 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
      hAB4 hBC4 hCG23
  have hi : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hA5 : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackU5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB5 : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackV5] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC5 : 0 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackR5] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hAB5 : v 5 =
      (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC5 : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowV5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG5 : nextColumns r L 5 =
      (r 5 + 1) % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowR5] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  have hSixth := sixth_three_core (u 5) (v 5) (r 5) (nextColumns r L 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (hLower hU4)
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA5 hB5 hC5 hAB5 hBC5 hCG5
  exact ⟨hSaved, hU4, hSixth⟩

private theorem ten_bit_div (x : Nat) (hx : x ≤ 1) :
    (10 + x) / 10 = 1 := by omega

private theorem next_sub_six (N : Nat) : N + 1 - 6 = N - 5 := by omega

private theorem terminal_three_low_sixth_core
    (a x y z e b d : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : a = (9 + x) / 10)
    (hE : e = 9 + (3 + a) % 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hD : d = (b + 1) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ e = 12 ∧ b = 4 ∧ d = 9 := by
  rcases bit_cases x hx with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceDiv] at hA
  all_goals subst a
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hE
  all_goals subst e
  all_goals rcases bit_cases y hy with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hB
  all_goals subst b
  all_goals rcases bit_cases z hz with rfl | rfl
  all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at hD
  all_goals subst d
  all_goals simp_all

private theorem delayed_nine_contradiction
    (a e b d y z : Nat)
    (hE : e = a % 10 + 9) (hER : 0 = (e + y) / 10)
    (hB : b = (e + 1) % 10 + (e + y) % 10)
    (hBR : 0 = (b + z) / 10)
    (hD : d = b % 10 + (b + z) % 10)
    (hLow : d ≤ 9) : False := by
  have hE9 : e = 9 := by omega
  have hY0 : y = 0 := by omega
  subst e
  subst y
  simp only [Nat.reduceAdd, Nat.reduceMod] at hB
  subst b
  have hZ0 : z = 0 := by omega
  subst z
  simp only [Nat.reduceAdd, Nat.reduceMod] at hD
  omega

/-- Exact low D5 and D6 suffice for the terminal100 contradiction.
The actual consumer derives both from the original next-palindrome parent. -/
theorem terminal_eleven_three_sixth_impossible
    (g d : Nat → Nat) (N : Nat) (hg : Admissible N g) (hN : 7 ≤ N)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcB : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hOld : ElevenGlobalFifthResult g d N)
    (hG4 : g 4 = 3) (hG5 : g 5 = 9)
    (hMap5 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 5 = d 5)
    (hMap6 : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 6 = d 6)
    (hD5 : d 5 ≤ 9) (hD6 : d 6 ≤ 9) : False := by
  let e := nextColumns g N
  let b := nextColumns e (N + 1)
  have hEFlat : carry e (N + 1) = 0 := hcE
  have hBFlat : carry b (N + 1) = 0 := hcB
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using
      admissible_next g N hg
  have hb : Admissible (N + 1) b := by
    simpa only [nextWidth, hEFlat, if_true] using admissible_next e (N + 1) he
  obtain ⟨hLowG4, _hGBack3, _hE3, hLowE4, hLowB4,
    _hReverseG4, _hEmitE4, _hReverseE4, _hEmitB4, _hReverseB4,
    _hEmitD4, hScalars, _hD3⟩ := hOld
  have hSelected := hScalars.2.2.2.2.2.2.1 (Or.inl hG4)
  have hE4 : e 4 = 5 := hSelected.1
  have hB4 : b 4 = 10 + carry e (N - 4) := hSelected.2.1
  have h4N : 4 < N := Nat.lt_of_lt_of_le (by decide : 4 < 7) hN
  have h5N : 5 < N := Nat.lt_of_lt_of_le (by decide : 5 < 7) hN
  have h6N : 6 < N := Nat.lt_of_lt_of_le (by decide : 6 < 7) hN
  have h5Next : 5 < N + 1 := Nat.lt_trans h5N (Nat.lt_succ_self N)
  have h6Next : 6 < N + 1 := Nat.lt_trans h6N (Nat.lt_succ_self N)
  have hLowG5 : carry g 5 = 0 := by
    change (g 4 + carry g 4) / 10 = 0
    rw [hG4, hLowG4]
  have hLowE5 : carry e 5 = 0 := by
    change (e 4 + carry e 4) / 10 = 0
    rw [hE4, hLowE4]
  have hLowB5 : carry b 5 = 1 := by
    change (b 4 + carry b 4) / 10 = 1
    rw [hB4, hLowB4, Nat.add_zero]
    exact ten_bit_div (carry e (N - 4))
      (carry_bounded e (N + 1) he.2.2.1 (N - 4)
        (Nat.le_trans (Nat.sub_le N 4) (Nat.le_succ N)))
  have hGReverse5 : carry g (N - 5) = (9 + carry g (N - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5] using
      (folded_carry_transition g N 5 h5N hg.2.2.2.1).2
  have hDelay4 : extended g N (N - 5) = (3 + carry g (N - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG4] using
      folded_delay_update g N 4 h4N hg.2.2.2.1
  have hE5 : e 5 = 9 + (3 + carry g (N - 5)) % 10 := by
    simpa only [hDelay4, hG5, hLowG5, Nat.add_zero, Nat.reduceMod] using
      folded_emission_overflow g N 5 h5N hcG
  have hB5 : b 5 = e 5 % 10 + (e 5 + carry e (N - 5)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE5, Nat.add_zero] using
      folded_emission_no_overflow e (N + 1) 5 h5Next he.2.2.2.1 hEFlat
  have hD5Eq : d 5 = (b 5 + 1) % 10 + (b 5 + carry b (N - 5)) % 10 := by
    have h := folded_emission_no_overflow b (N + 1) 5 h5Next hb.2.2.2.1 hBFlat
    simpa only [Nat.add_sub_cancel, hLowB5] using hMap5.symm.trans h
  obtain ⟨hGBack6, hEBack6, hBBack6, hE5Twelve, hB5Four, _hD5Nine⟩ :=
    terminal_three_low_sixth_core
      (carry g (N - 5)) (carry g (N - 6))
      (carry e (N - 5)) (carry b (N - 5)) (e 5) (b 5) (d 5)
      (carry_bounded g N hg.2.2.1 (N - 6) (Nat.sub_le N 6))
      (carry_bounded e (N + 1) he.2.2.1 (N - 5)
        (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N)))
      (carry_bounded b (N + 1) hb.2.2.1 (N - 5)
        (Nat.le_trans (Nat.sub_le N 5) (Nat.le_succ N)))
      hGReverse5 hE5 hB5 hD5Eq hD5
  have hLowG6 : carry g 6 = 0 := by
    change (g 5 + carry g 5) / 10 = 0
    rw [hG5, hLowG5]
  have hLowE6 : carry e 6 = 1 := by
    change (e 5 + carry e 5) / 10 = 1
    rw [hE5Twelve, hLowE5]
  have hLowB6 : carry b 6 = 0 := by
    change (b 5 + carry b 5) / 10 = 0
    rw [hB5Four, hLowB5]
  have hDelay5 : extended g N (N - 6) = 9 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hG5, hGBack6,
      Nat.add_zero, Nat.reduceMod] using
      folded_delay_update g N 5 h5N hg.2.2.2.1
  have hE6 : e 6 = g 6 % 10 + 9 := by
    simpa only [hDelay5, hLowG6, Nat.add_zero] using
      folded_emission_overflow g N 6 h6N hcG
  have hEReverse6 : 0 = (e 6 + carry e (N - 6)) / 10 := by
    simpa only [next_sub_six, Nat.add_sub_cancel, hEBack6] using
      (folded_carry_transition e (N + 1) 6 h6Next he.2.2.2.1).2
  have hB6 : b 6 = (e 6 + 1) % 10 + (e 6 + carry e (N - 6)) % 10 := by
    simpa only [Nat.add_sub_cancel, hLowE6] using
      folded_emission_no_overflow e (N + 1) 6 h6Next he.2.2.2.1 hEFlat
  have hBReverse6 : 0 = (b 6 + carry b (N - 6)) / 10 := by
    simpa only [next_sub_six, Nat.add_sub_cancel, hBBack6] using
      (folded_carry_transition b (N + 1) 6 h6Next hb.2.2.2.1).2
  have hD6Eq : d 6 = b 6 % 10 + (b 6 + carry b (N - 6)) % 10 := by
    have h := folded_emission_no_overflow b (N + 1) 6 h6Next hb.2.2.2.1 hBFlat
    simpa only [Nat.add_sub_cancel, hLowB6, Nat.add_zero] using hMap6.symm.trans h
  exact delayed_nine_contradiction (g 6) (e 6) (b 6) (d 6)
    (carry e (N - 6)) (carry b (N - 6))
    hE6 hEReverse6 hB6 hBReverse6 hD6Eq hD6

#print axioms physical_eleven_three_sixth
#print axioms terminal_eleven_three_sixth_impossible
end P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction
