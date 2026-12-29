import P196.Direct196Nongrowth.Earlier000TenFourthThirteenObstruction

/-! SOURCE_ONLY_UNCOMPILED.
G3=10,G4=15 fixes reverse5=010. The SAME U4=11 ancestor lower
bound is imported from Earlier000TenFourthThirteenObstruction.
With U5>=7, the original three flat rows force U5=V5=R5=9 and G5=18.
No terminal low-coordinate or actual palindrome premise occurs here. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthFifteenObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenFourthThirteenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem fifteen_ports_core
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 15 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 11 ∧ b = 3 ∧ c = 7 ∧ x = 0 ∧ y = 1 ∧ z = 0 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem ten_fifteen_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 15 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 11 ∧ b = 3 ∧ c = 7 ∧ x = 0 ∧ y = 1 ∧ z = 0 := by
  exact fifteen_ports_core a b c x y z hc hx hy hz hAB hBC hCG

private theorem zero_one_zero_core
    (a b c g x y z : Nat) (hy : y ≤ 1) (hLower : 7 ≤ a)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ g = 18 := by
  have hA9 : a ≤ 9 := by omega
  have hC9 : c ≤ 9 := by omega
  have hANine : a = 9 := by
    by_cases hA8 : a ≤ 8
    · have hM1 : (a + 1) % 10 = a + 1 := Nat.mod_eq_of_lt (by omega)
      have hM2 : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
      rw [hM1, hM2] at hAB
      have hB15 : 15 ≤ b := by omega
      have hBMod : b % 10 = b - 10 := by omega
      have hBYMod : (b + y) % 10 = b + y - 10 := by omega
      rw [hBMod, hBYMod] at hBC
      omega
    · omega
  have hX : x = 0 := by omega
  have hBNine : b = 9 := by
    simpa only [hANine, hX, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hAB
  have hY : y = 1 := by omega
  have hCNine : c = 9 := by
    simpa only [hBNine, hY, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero] using hBC
  have hZ : z = 0 := by omega
  have hGEighteen : g = 18 := by
    simpa only [hCNine, hZ, Nat.add_zero, Nat.reduceMod, Nat.reduceAdd] using hCG
  exact ⟨hANine, hBNine, hCNine, hX, hY, hZ, hGEighteen⟩

theorem zero_one_zero_sixth_nines
    (a b c g x y z : Nat) (hy : y ≤ 1) (hLower : 7 ≤ a)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ g = 18 := by
  exact zero_one_zero_core a b c g x y z hy hLower hA hB hC hAB hBC hCG

theorem physical_ten_fifteen_fifth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 15) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 10 15 ∧
    u 4 = 11 ∧ v 4 = 3 ∧ r 4 = 7 ∧
    carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 := by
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
  have hCGFifteen : 15 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [Nat.sub_self, Nat.add_zero, hRL5] using hCG4
  exact ⟨hSaved, ten_fifteen_fifth_ports (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (hTen rfl).2
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hAB4 hBC4 hCGFifteen⟩

private theorem active_sixth (L : Nat) (hL : 6 ≤ L) : 5 < L := by omega

theorem physical_ten_fifteen_sixth_nines
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 15) (hLower : 7 ≤ u 5) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    TenElevenFifthResult u L 10 15 ∧
    u 5 = 9 ∧ v 5 = 9 ∧ r 5 = 9 ∧
    carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧
    carry r (L - 6) = 0 ∧ g 5 = 18 := by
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
  obtain ⟨_hSavedPorts, _hU4, _hV4, hR4, hUB5, hVB5, hRB5⟩ :=
    physical_ten_fifteen_fifth_ports u L hu hcU hcV0 hP
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, _hAB4, _hBC4, _hCG4, _hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = 0 := by
    change (r 4 + carry r 4) / 10 = 0
    simp only [hR4, hRL4, Nat.reduceAdd, Nat.reduceDiv]
  have hi : 5 < L := active_sixth L hL
  have hA : 0 = (u 5 + carry u (L - 6)) / 10 := by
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
  exact ⟨hSaved, zero_one_zero_sixth_nines (u 5) (v 5) (r 5) (g 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    hLower hA hB hC hAB hBC hCG⟩

#print axioms ten_fifteen_fifth_ports
#print axioms zero_one_zero_sixth_nines
#print axioms physical_ten_fifteen_fifth_ports
#print axioms physical_ten_fifteen_sixth_nines
end P196.Direct196Nongrowth.Earlier000TenFourthFifteenObstruction
