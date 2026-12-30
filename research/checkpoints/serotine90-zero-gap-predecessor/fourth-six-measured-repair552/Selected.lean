import P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction

/-! SOURCE_ONLY_UNCOMPILED.
The original G3=10,G4=6 balances fix U4/V4/R4=10/1/2.
The SAME U4=10 ancestor lower bound is imported from the preceding module.
With U5>=6, the two zero reverse carries force U5/V5/R5=9/9/18
and G5=16+backR6. No terminal low-coordinate premise is used here. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthSixObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem six_ports_core
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 6 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 1 ∧ c = 2 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem ten_six_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 6 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 1 ∧ c = 2 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  exact six_ports_core a b c x y z hc hx hy hz hAB hBC hCG

private theorem two_zero_high_core
    (a b c g x y z : Nat) (hz : z ≤ 1) (hLower : 6 ≤ a)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    a = 9 ∧ b = 9 ∧ c = 18 ∧ x = 0 ∧ y = 0 ∧
    g = 16 + z ∧ (g = 16 ∨ g = 17) := by
  have hA9 : a ≤ 9 := by omega
  have hB9 : b ≤ 9 := by omega
  have hANine : a = 9 := by
    by_cases hA8 : a ≤ 8
    · have hM1 : (a + 1) % 10 = a + 1 := Nat.mod_eq_of_lt (by omega)
      have hM2 : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
      rw [hM1, hM2] at hAB
      omega
    · omega
  have hX : x = 0 := by omega
  have hBNine : b = 9 := by
    simpa only [hANine, hX, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hAB
  have hY : y = 0 := by omega
  have hCEighteen : c = 18 := by
    simpa only [hBNine, hY, Nat.add_zero, Nat.reduceMod, Nat.reduceAdd] using hBC
  have hMod : (18 + z) % 10 = 8 + z := by omega
  have hG : g = 16 + z := by
    simpa only [hCEighteen, hMod, Nat.reduceMod, ← Nat.add_assoc,
      Nat.reduceAdd] using hCG
  exact ⟨hANine, hBNine, hCEighteen, hX, hY, hG, by omega⟩

theorem two_reverse_zero_sixth_high
    (a b c g x y z : Nat) (hz : z ≤ 1) (hLower : 6 ≤ a)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    a = 9 ∧ b = 9 ∧ c = 18 ∧ x = 0 ∧ y = 0 ∧
    g = 16 + z ∧ (g = 16 ∨ g = 17) := by
  exact two_zero_high_core a b c g x y z hz hLower hA hB hAB hBC hCG

theorem physical_ten_six_fifth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 6) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 10 6 ∧
    u 4 = 10 ∧ v 4 = 1 ∧ r 4 = 2 ∧
    carry u (L - 5) = 0 ∧ carry v (L - 5) = 0 ∧ carry r (L - 5) = 1 := by
  have hSaved := hP
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, _hUL5, _hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, hAB4, hBC4, hCG4, hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = (r 4 + 1) / 10 := by
    change (r 4 + carry r 4) / 10 = (r 4 + 1) / 10
    rw [hRL4]
  have hCGSix : 6 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    have hCG4Named : 6 + 10 * (carry r 5 + (10 - 10)) =
        2 * r 4 + 1 + carry r (L - 5) := hCG4
    simpa only [Nat.sub_self, Nat.add_zero, hRL5] using hCG4Named
  exact ⟨hSaved, ten_six_fifth_ports (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (hTen rfl).2
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hAB4 hBC4 hCGSix⟩

private theorem active_sixth (L : Nat) (hL : 6 ≤ L) : 5 < L := by omega

theorem physical_ten_six_sixth_high
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 6) (hLower : 6 ≤ u 5) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    TenElevenFifthResult u L 10 6 ∧
    u 5 = 9 ∧ v 5 = 9 ∧ r 5 = 18 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 0 ∧
    g 5 = 16 + carry r (L - 6) ∧ (g 5 = 16 ∨ g 5 = 17) := by
  have hSaved := hP
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hSavedPorts, _hU4, _hV4, hR4, hUB5, hVB5, _hRB5⟩ :=
    physical_ten_six_fifth_ports u L hu hcU hcV0 hP
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, _hAB4, _hBC4, _hCG4, _hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = 0 := by
    change (r 4 + carry r 4) / 10 = 0
    have hR4Named : r 4 = 2 := hR4
    have hRL4Named : carry r 4 = 1 := hRL4
    simp only [hR4Named, hRL4Named, Nat.reduceAdd, Nat.reduceDiv]
  have hi : 5 < L := active_sixth L hL
  have hA : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB : 0 = (v 5 + carry v (L - 6)) / 10 := by
    have hVB5Named : carry v (L - 5) = 0 := hVB5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB5Named] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hAB : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    have hVL5Named : carry v 5 = 0 := hVL5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5Named, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG : g 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL5, Nat.add_zero] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  exact ⟨hSaved, two_reverse_zero_sixth_high (u 5) (v 5) (r 5) (g 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hLower hA hB hAB hBC hCG⟩

#print axioms ten_six_fifth_ports
#print axioms two_reverse_zero_sixth_high
#print axioms physical_ten_six_fifth_ports
#print axioms physical_ten_six_sixth_high
end P196.Direct196Nongrowth.Earlier000TenFourthSixObstruction
