import P196.Direct196Nongrowth.Earlier000TenFourthFourSeed

/-! SOURCE_ONLY_UNCOMPILED.
The SAME G3=10,G4=3 branch has reverse5=110. The supplied original
ancestor upper bound and terminal range force the exact sixth profile.
At the next column, an ancestor lower bound then gives G6<=1.
No terminal or palindrome hypothesis is hidden in these raw endpoints. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthThreeObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem three_ports_core
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 3 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem ten_three_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 3 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  exact three_ports_core a b c x y z hc hx hy hz hAB hBC hCG

private theorem one_one_zero_core
    (a b c g x y z : Nat) (ha : a ≤ 15)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10)
    (hG : g = 6 ∨ g = 15) :
    a = 15 ∧ b = 11 ∧ c = 3 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ g = 6 := by
  have hA9 : 9 ≤ a := by omega
  have hAQ : (a + 1) / 10 = 1 := by omega
  have hABBalance : b + 20 = 2 * a + 1 + x := by
    have hM1 := Nat.mod_add_div (a + 1) 10
    have hM2 := Nat.mod_add_div (a + x) 10
    omega
  have hB9 : 9 ≤ b := by omega
  have hB12 : b ≤ 12 := by omega
  have hC9 : c ≤ 9 := by omega
  have hCM : c % 10 = c := Nat.mod_eq_of_lt (by omega)
  have hCZM : (c + z) % 10 = c + z := Nat.mod_eq_of_lt (by omega)
  rw [hCM, hCZM] at hCG
  have hB10 : 10 ≤ b := by
    by_cases hNine : b = 9
    · have hY : y = 1 := by omega
      have hCNine : c = 9 := by
        simpa only [hNine, hY, Nat.reduceAdd, Nat.reduceMod] using hBC
      rcases hG with hSix | hFifteen <;> omega
    · omega
  have hBQ : b / 10 = 1 := by omega
  have hBCBalance : c + 20 = 2 * b + y := by
    have hM1 := Nat.mod_add_div b 10
    have hM2 := Nat.mod_add_div (b + y) 10
    omega
  rcases hG with hSix | hFifteen
  · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hSix⟩
  · omega

theorem one_one_zero_sixth_six
    (a b c g x y z : Nat) (ha : a ≤ 15)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10)
    (hG : g = 6 ∨ g = 15) :
    a = 15 ∧ b = 11 ∧ c = 3 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ g = 6 := by
  exact one_one_zero_core a b c g x y z ha hx hy hz hA hB hC hAB hBC hCG hG

private theorem seventh_small_core
    (a b c g x y z : Nat) (hLower : 8 ≤ a)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) : g ≤ 1 := by
  have hA9 : a ≤ 9 := by omega
  have hC9 : c ≤ 9 := by omega
  have hANine : a = 9 := by
    by_cases hEight : a = 8
    · have hAX : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
      rw [hAX, hEight] at hAB
      simp only [Nat.reduceAdd, Nat.reduceMod] at hAB
      have hB17 : 17 ≤ b := by omega
      have hB18 : b ≤ 18 := by omega
      have hM1 : (b + 1) % 10 = b + 1 - 10 := by omega
      have hM2 : (b + y) % 10 = b + y - 10 := by omega
      rw [hM1, hM2] at hBC
      omega
    · omega
  have hX : x = 0 := by omega
  have hBNine : b = 9 := by
    simpa only [hANine, hX, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hAB
  have hY : y = 1 := by omega
  have hCZero : c = 0 := by
    simpa only [hBNine, hY, Nat.reduceAdd, Nat.reduceMod] using hBC
  have hGZ : g = z := by
    simpa only [hCZero, Nat.zero_add, Nat.zero_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hz (by decide : 1 < 10))] using hCG
  exact hGZ.symm ▸ hz

theorem zero_one_zero_seventh_small
    (a b c g x y z : Nat) (hLower : 8 ≤ a)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) : g ≤ 1 := by
  exact seventh_small_core a b c g x y z hLower hx hy hz hA hB hC hAB hBC hCG

def TenThreeSixthPorts (u : Nat → Nat) (L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  u 5 = 15 ∧ v 5 = 11 ∧ r 5 = 3 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0 ∧
  nextColumns r L 5 = 6

theorem physical_ten_three_fifth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 3) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 10 3 ∧
    u 4 = 9 ∧ v 4 = 0 ∧ r 4 = 1 ∧
    carry u (L - 5) = 1 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 := by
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
  have hCGThree : 3 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [Nat.sub_self, Nat.add_zero, hRL5] using hCG4
  exact ⟨hSaved, ten_three_fifth_ports (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (hTen rfl).2
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hAB4 hBC4 hCGThree⟩

theorem physical_ten_three_sixth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 3) (hUpper : u 5 ≤ 15)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 15) :
    TenElevenFifthResult u L 10 3 ∧ TenThreeSixthPorts u L := by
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
  obtain ⟨_hSaved, _hU4, _hV4, hR4, hUB5, hVB5, hRB5⟩ :=
    physical_ten_three_fifth_ports u L hu hcU hcV0 hP
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, _hAB4, _hBC4, _hCG4, _hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = 0 := by
    change (r 4 + carry r 4) / 10 = 0
    simp only [hR4, hRL4, Nat.reduceAdd, Nat.reduceDiv]
  have hi : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hA : 1 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB5] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC : 0 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB5] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hAB : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG : g 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL5, Nat.add_zero] using
      folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  exact ⟨hSaved, one_one_zero_sixth_six (u 5) (v 5) (r 5) (g 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6)) hUpper
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA hB hC hAB hBC hCG hG⟩

theorem physical_ten_three_seventh_small
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hPrior : TenElevenFifthResult u L 10 3 ∧ TenThreeSixthPorts u L)
    (hLower : 8 ≤ u 6) :
    (TenElevenFifthResult u L 10 3 ∧ TenThreeSixthPorts u L) ∧
    nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 1 := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨hU5, hV5, hR5, hUB6, hVB6, hRB6, _hG5⟩ := hPrior.2
  have hUL5 : carry u 5 = 1 := hPrior.1.2.2.2.2.2.2.2.2.2.1
  have hVL5 : carry v 5 = 0 := hPrior.1.2.2.2.2.2.2.2.2.2.2.1
  have hRL5 : carry r 5 = 0 := by
    have hOld := physical_ten_three_fifth_ports u L hu hcU hcV hPrior.1
    have hR4 : r 4 = 1 := hOld.2.2.2.1
    have hRL4 : carry r 4 = 1 := hPrior.1.2.2.2.2.2.2.2.2.1
    change (r 4 + carry r 4) / 10 = 0
    simp only [hR4, hRL4, Nat.reduceAdd, Nat.reduceDiv]
  have hUL6 : carry u 6 = 1 := by
    change (u 5 + carry u 5) / 10 = 1
    simp only [hU5, hUL5, Nat.reduceAdd, Nat.reduceDiv]
  have hVL6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    simp only [hV5, hVL5, Nat.add_zero, Nat.reduceDiv]
  have hRL6 : carry r 6 = 0 := by
    change (r 5 + carry r 5) / 10 = 0
    simp only [hR5, hRL5, Nat.add_zero, Nat.reduceDiv]
  have hi : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have hA : 0 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 hi hu.2.2.2.1).2
  have hB : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6] using
      (folded_carry_transition v L 6 hi hv.2.2.2.1).2
  have hC : 0 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB6] using
      (folded_carry_transition r L 6 hi hr.2.2.2.1).2
  have hAB : v 6 = (u 6 + 1) % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL6] using
      folded_emission_no_overflow u L 6 hi hu.2.2.2.1 hcU
  have hBC : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL6] using
      folded_emission_no_overflow v L 6 hi hv.2.2.2.1 hcV0
  have hCG : g 6 = r 6 % 10 + (r 6 + carry r (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL6, Nat.add_zero] using
      folded_emission_no_overflow r L 6 hi hr.2.2.2.1 hcR0
  exact ⟨hPrior, zero_one_zero_seventh_small (u 6) (v 6) (r 6) (g 6)
    (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7)) hLower
    (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7))
    hA hB hC hAB hBC hCG⟩

#print axioms ten_three_fifth_ports
#print axioms one_one_zero_sixth_six
#print axioms zero_one_zero_seventh_small
#print axioms physical_ten_three_fifth_ports
#print axioms physical_ten_three_sixth_ports
#print axioms physical_ten_three_seventh_small
end P196.Direct196Nongrowth.Earlier000TenFourthThreeObstruction
