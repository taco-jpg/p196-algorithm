import P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink

/-! SOURCE_ONLY_UNCOMPILED.
The SAME fourth output6 forces three zero reverse carries.
The retained growing Q3=3 history supplies U4>=3; two flat emissions then
contradict the third zero reverse carry. No D3/D4 or parity premise is used. -/
namespace P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth
open P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem thirteen_six_tail
    (b c g x y z : Nat)
    (hP : FourthNineProfiles 13 b c g x y z) (hG : g = 6) :
    b = 6 ∧ c = 13 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, _, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hB : 6 ≤ b ∧ b ≤ 7 := by omega
  have hBQ : (b + 1) / 10 = 0 := by omega
  rw [hBQ] at hVR
  have hC : 13 ≤ c ∧ c ≤ 16 := by omega
  have hCQ : c / 10 = 1 := by omega
  rw [hCQ, hG] at hRG
  have hC13 : c = 13 := by omega
  exact ⟨by omega, hC13, by omega, by omega, by omega⟩

/-- Retain the original equations and select their exact output-six ports. -/
theorem low_six_fourth_profiles
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z) (hG : g = 6) :
    FourthNineProfiles a b c g x y z ∧
    a = 13 ∧ b = 6 ∧ c = 13 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  have hRef : RefinedFourthScalars g 0 3 9 :=
    Or.inl ⟨rfl, rfl, rfl, Or.inr (Or.inr (Or.inl hG))⟩
  have hLink := terminal_fourth_upstream_link a b c g x y z 0 3 9 hP hRef
  have hA : a = 13 := hLink.2.2.2.1 (Or.inl hG)
  have hTail := thirteen_six_tail b c g x y z (by simpa only [hA] using hP) hG
  exact ⟨hP, hA, hTail⟩

private theorem zero_reverse_first_lower
    (a b x : Nat) (hLower : 3 ≤ a)
    (hA : 0 = (a + x) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10) : 7 ≤ b := by
  have hAX : a + x < 10 := by omega
  by_cases hNine : a = 9
  · have hX : x = 0 := by omega
    rw [hNine, hX] at hAB
    simp only [Nat.reduceAdd, Nat.reduceMod] at hAB
    omega
  · have hA1 : a + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hA1, Nat.mod_eq_of_lt hAX] at hAB
    omega

private theorem zero_reverse_second_lower
    (b c y : Nat) (hLower : 7 ≤ b)
    (hB : 0 = (b + y) / 10)
    (hBC : c = b % 10 + (b + y) % 10) : 14 ≤ c := by
  have hBY : b + y < 10 := by omega
  have hB10 : b < 10 := by omega
  rw [Nat.mod_eq_of_lt hB10, Nat.mod_eq_of_lt hBY] at hBC
  omega

private theorem zero_reverse_high_impossible
    (c z : Nat) (hLower : 14 ≤ c) (hC : 0 = (c + z) / 10) : False := by
  omega

/-- The U4=9 boundary is included; its emitted V4 is9. -/
theorem zero_reverse_triple_impossible
    (a b c x y z : Nat) (hLower : 3 ≤ a)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10) : False := by
  have hBLower := zero_reverse_first_lower a b x hLower hA hAB
  have hCLower := zero_reverse_second_lower b c y hBLower hB hBC
  exact zero_reverse_high_impossible c z hCLower hC

private theorem three_delay_sum
    (a x : Nat) (hx : x ≤ 1) : 3 ≤ a % 10 + (3 + x) % 10 := by
  have hSmall : 3 + x < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall]
  omega

/-- Reuse the actual growing delay at index3 to bound the output at index4. -/
theorem growing_fourth_lower_of_third_three
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 = 3) :
    3 ≤ nextColumns q K 4 := by
  have hBit := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hDelay : extended q K (K - 4) = (q 3 + carry q (K - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 3 (by omega) hq.2.2.2.1
  have hEmit := folded_emission_overflow q K 4 (by omega) hGrow
  rw [hDelay, hThird] at hEmit
  rw [hEmit]
  exact three_delay_sum (q 4 + carry q 4) (carry q (K - 4)) hBit

/-- All three reverse quotients and both emissions use the SAME supplied rows. -/
theorem physical_six_impossible
    (u : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hFourth : FourthNineResult u L g3)
    (hG : g3 = 6) (hLower : 3 ≤ u 4) : False := by
  let v := nextColumns u L
  let r := nextColumns v L
  change carry v L = 0 at hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have hPorts : FourthNineProfiles (u 3) (v 3) (r 3) g3
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) :=
    hFourth.2.2.2.2.2.2.2.2.1
  have hSelected := low_six_fourth_profiles (u 3) (v 3) (r 3) g3
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hPorts hG
  obtain ⟨_hOldPorts, hU3, hV3, _hR3, hBackU4, hBackV4, hBackR4⟩ := hSelected
  have hLowU3 : carry u 3 = 0 := hFourth.2.2.2.2.2.1
  have hLowV3 : carry v 3 = 1 := hFourth.2.2.2.2.2.2.1
  have hLowU4 : carry u 4 = 1 := by
    change (u 3 + carry u 3) / 10 = 1
    rw [hU3, hLowU3]
  have hLowV4 : carry v 4 = 0 := by
    change (v 3 + carry v 3) / 10 = 0
    rw [hV3, hLowV3]
  have hi : 4 < L := by omega
  have hA : 0 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackU4] using
      (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hB : 0 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackV4] using
      (folded_carry_transition v L 4 hi hv.2.2.2.1).2
  have hC : 0 = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hBackR4] using
      (folded_carry_transition r L 4 hi hr.2.2.2.1).2
  have hAB : v 4 = (u 4 + 1) % 10 + (u 4 + carry u (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowU4] using
      folded_emission_no_overflow u L 4 hi hu.2.2.2.1 hcU
  have hBC : r 4 = v 4 % 10 + (v 4 + carry v (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hLowV4, Nat.add_zero] using
      folded_emission_no_overflow v L 4 hi hv.2.2.2.1 hcV
  exact zero_reverse_triple_impossible (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    hLower hA hB hC hAB hBC

#print axioms low_six_fourth_profiles
#print axioms zero_reverse_triple_impossible
#print axioms growing_fourth_lower_of_third_three
#print axioms physical_six_impossible
end P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
