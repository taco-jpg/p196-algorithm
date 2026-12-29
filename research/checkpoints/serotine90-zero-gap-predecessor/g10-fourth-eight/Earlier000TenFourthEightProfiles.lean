import P196.Direct196Nongrowth.Earlier000TenElevenFifth

/-! SOURCE_ONLY_UNCOMPILED.
The original G3=10,G4=8 balances force SAME U4/V4/R4=10/1/3.
Retain the complete prior fifth result and its actual next carry state.
The next three flat emissions give G5≤15 without a terminal low premise. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenEightUpstream (u : Nat → Nat) (L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  TenElevenFifthResult u L 10 8 ∧
  u 4 = 10 ∧ v 4 = 1 ∧ r 4 = 3 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0

private theorem eight_ports_core
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 8 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 1 ∧ c = 3 ∧ x = 0 ∧ y = 1 ∧ z = 1 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem ten_eight_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 8 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 1 ∧ c = 3 ∧ x = 0 ∧ y = 1 ∧ z = 1 := by
  exact eight_ports_core a b c x y z hc hx hy hz hAB hBC hCG

private theorem zero_one_one_upper_core
    (a b c g x y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) : g ≤ 15 := by
  have hAX : a + x ≤ 9 := by omega
  have hA9 : a ≤ 9 := by omega
  have hB9 : 9 ≤ b := by omega
  have hC9 : 9 ≤ c := by omega
  have hB18 : b ≤ 18 := by
    by_cases hA8 : a ≤ 8
    · have hLinear : b = 2 * a + 1 + x := by omega
      omega
    · have hANine : a = 9 := by omega
      have hX : x = 0 := by omega
      have hBNine : b = 9 := by
        simpa only [hANine, hX, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hAB
      omega
  have hC17 : c ≤ 17 := by
    by_cases hBNine : b = 9
    · have hY : y = 1 := by omega
      have hCNine : c = 9 := by
        simpa only [hBNine, hY, Nat.reduceAdd, Nat.reduceMod] using hBC
      omega
    · have hB10 : 10 ≤ b := by omega
      have hLinear : c + 20 = 2 * b + y := by omega
      omega
  by_cases hCNine : c = 9
  · have hZ : z = 1 := by omega
    have hGNine : g = 9 := by
      simpa only [hCNine, hZ, Nat.reduceAdd, Nat.reduceMod] using hCG
    omega
  · have hC10 : 10 ≤ c := by omega
    have hLinear : g + 20 = 2 * c + z := by omega
    omega

theorem zero_one_one_sixth_upper
    (a b c g x y z : Nat) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) : g ≤ 15 := by
  exact zero_one_one_upper_core a b c g x y z hy hz hA hB hC hAB hBC hCG

theorem physical_ten_eight_fifth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 8) :
    TenEightUpstream u L := by
  have hSaved := hP
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, hAB4, hBC4, hCG4, hTen, _hEleven⟩ := hP
  have hRLow4 : carry r 4 = 1 := hRL4
  have hULow5 : carry u 5 = 1 := hUL5
  have hVLow5 : carry v 5 = 0 := hVL5
  have hAB : v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) := hAB4
  have hBC : r 4 = 2 * v 4 + carry v (L - 5) := hBC4
  have hCGNamed : 8 + 10 * (carry r 5 + (10 - 10)) =
      2 * r 4 + 1 + carry r (L - 5) := hCG4
  have hRNext : carry r 5 = (r 4 + 1) / 10 := by
    change (r 4 + carry r 4) / 10 = (r 4 + 1) / 10
    rw [hRLow4]
  have hCG : 8 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [Nat.sub_self, Nat.add_zero, hRNext] using hCGNamed
  have hC9 : r 4 ≤ 9 := (hTen rfl).2
  have hNew := ten_eight_fifth_ports (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    hC9
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hAB hBC hCG
  obtain ⟨hU4, hV4, hR4, hUB5, hVB5, hRB5⟩ := hNew
  have hRLow5 : carry r 5 = 0 := by
    change (r 4 + carry r 4) / 10 = 0
    simp only [hR4, hRLow4, Nat.reduceAdd, Nat.reduceDiv]
  exact ⟨hSaved, hU4, hV4, hR4, hUB5, hVB5, hRB5, hULow5, hVLow5, hRLow5⟩

theorem physical_ten_eight_sixth_upper
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 8) :
    TenEightUpstream u L ∧
      nextColumns (nextColumns (nextColumns u L) L) L 5 ≤ 15 := by
  have hPorts := physical_ten_eight_fifth_ports u L hu hcU hcV hP
  have hSaved := hPorts
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  obtain ⟨_hP, _hU4, _hV4, _hR4, hUB5, hVB5, hRB5, hUL5, hVL5, hRL5⟩ := hPorts
  have hVBack5 : carry v (L - 5) = 1 := hVB5
  have hRBack5 : carry r (L - 5) = 1 := hRB5
  have hVLow5 : carry v 5 = 0 := hVL5
  have hRLow5 : carry r 5 = 0 := hRL5
  have hi : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hA : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack5] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC : 1 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hAB : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hVFlat
  have hCG : nextColumns r L 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow5, Nat.add_zero] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hRFlat
  have hUpper := zero_one_one_sixth_upper (u 5) (v 5) (r 5) (nextColumns r L 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA hB hC hAB hBC hCG
  exact ⟨hSaved, hUpper⟩

#print axioms ten_eight_fifth_ports
#print axioms zero_one_one_sixth_upper
#print axioms physical_ten_eight_fifth_ports
#print axioms physical_ten_eight_sixth_upper
end P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
