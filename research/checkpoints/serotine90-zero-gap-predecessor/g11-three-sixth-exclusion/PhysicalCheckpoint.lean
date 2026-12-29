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

#print axioms physical_eleven_three_sixth
end P196.Direct196Nongrowth.Earlier000ElevenThreeSixthObstruction
