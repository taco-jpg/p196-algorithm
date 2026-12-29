import P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry

/-! SOURCE_ONLY_UNCOMPILED.
The original G3=10,G4=12 fifth profile has U4/V4/R4=10/2/5
and all three reverse5 carries1. With the SAME ancestor upper U5<=17,
a terminal G5 in {6,15} forces U5/V5/R5/G5=17/16/13/6 and reverseU6=1.
The separate retained ancestor window forces that exact reverseU6 to zero. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem twelve_ports_core
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 12 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 2 ∧ c = 5 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem ten_twelve_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 12 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 2 ∧ c = 5 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  exact twelve_ports_core a b c x y z hc hx hy hz hAB hBC hCG

private theorem one_low_ports_core
    (a b c g x y z : Nat) (ha : a ≤ 17)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10 + 1) = 2 * b + y)
    (hCG : g + 10 * (c / 10 + 1) = 2 * c + z)
    (hG : g = 6 ∨ g = 15) :
    a = 17 ∧ b = 16 ∧ c = 13 ∧ g = 6 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  have hB9 : 9 ≤ b := by omega
  have hC9 : 9 ≤ c := by omega
  have hB16 : b ≤ 16 := by omega
  have hB10 : 10 ≤ b := by
    by_cases hNine : b = 9
    · have hY : y = 1 := by omega
      have hCNine : c = 9 := by
        rw [hNine, hY] at hBC
        simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hBC
        omega
      have hZ : z = 1 := by omega
      simp only [hCNine, hZ, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hCG
      rcases hG with h6 | h15 <;> omega
    · omega
  have hBQuot : b / 10 = 1 := by omega
  rw [hBQuot] at hBC
  have hC13 : c ≤ 13 := by omega
  have hC10 : 10 ≤ c := by
    by_cases hNine : c = 9
    · have hZ : z = 1 := by omega
      simp only [hNine, hZ, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hCG
      rcases hG with h6 | h15 <;> omega
    · omega
  have hCQuot : c / 10 = 1 := by omega
  rw [hCQuot] at hCG
  rcases hG with h6 | h15
  · exact ⟨by omega, by omega, by omega, h6, by omega, by omega, by omega⟩
  · omega

theorem three_reverse_one_sixth_low_ports
    (a b c g x y z : Nat) (ha : a ≤ 17)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10 + 1) = 2 * b + y)
    (hCG : g + 10 * (c / 10 + 1) = 2 * c + z)
    (hG : g = 6 ∨ g = 15) :
    a = 17 ∧ b = 16 ∧ c = 13 ∧ g = 6 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  exact one_low_ports_core a b c g x y z ha hx hy hz hB hC hAB hBC hCG hG

theorem physical_ten_twelve_fifth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 12) :
    let v := nextColumns u L
    let r := nextColumns v L
    TenElevenFifthResult u L 10 12 ∧
    u 4 = 10 ∧ v 4 = 2 ∧ r 4 = 5 ∧
    carry u (L - 5) = 1 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 := by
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
  have hCGTwelve : 12 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [Nat.sub_self, Nat.add_zero, hRL5] using hCG4
  exact ⟨hSaved, ten_twelve_fifth_ports (u 4) (v 4) (r 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
    (hTen rfl).2
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
    hAB4 hBC4 hCGTwelve⟩

private theorem active_sixth (L : Nat) (hL : 6 ≤ L) : 5 < L := by omega

private theorem next_low_one (a x : Nat) (ha : a ≤ 17) (hx : x ≤ 1)
    (h : 1 = (a + x) / 10) : (a + 1) / 10 = 1 := by omega

theorem physical_ten_twelve_sixth_low_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : TenElevenFifthResult u L 10 12) (hUpper : u 5 ≤ 17)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 15) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    TenElevenFifthResult u L 10 12 ∧
    u 4 = 10 ∧ u 5 = 17 ∧ v 5 = 16 ∧ r 5 = 13 ∧ g 5 = 6 ∧
    carry u (L - 6) = 1 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0 := by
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
  obtain ⟨_hSavedPorts, hU4, _hV4, hR4, hUB5, hVB5, hRB5⟩ :=
    physical_ten_twelve_fifth_ports u L hu hcU hcV0 hP
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, _hAB4, _hBC4, _hCG4, _hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = 0 := by
    change (r 4 + carry r 4) / 10 = 0
    simp only [hR4, hRL4, Nat.reduceAdd, Nat.reduceDiv]
  have hi : 5 < L := active_sixth L hL
  have hx := carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hy := carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hz := carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6)
  have hA : 1 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB5] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC : 1 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB5] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hUL6 : carry u 6 = 1 := by
    change (u 5 + carry u 5) / 10 = 1
    rw [hUL5]
    exact next_low_one _ _ hUpper hx hA
  have hVL6 : carry v 6 = v 5 / 10 := by
    change (v 5 + carry v 5) / 10 = v 5 / 10
    simp only [hVL5, Nat.add_zero]
  have hRL6 : carry r 6 = r 5 / 10 := by
    change (r 5 + carry r 5) / 10 = r 5 / 10
    simp only [hRL5, Nat.add_zero]
  have hAB : v 5 + 20 = 2 * u 5 + 1 + carry u (L - 6) := by
    simpa only [Nat.reduceAdd, Nat.sub_sub, hUL6, hUB5, hUL5,
      Nat.reduceMul] using
      next_column_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC : r 5 + 10 * (v 5 / 10 + 1) =
      2 * v 5 + carry v (L - 6) := by
    simpa only [Nat.reduceAdd, Nat.sub_sub, hVL6, hVB5, hVL5,
      Nat.add_zero] using
      next_column_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  have hCG : g 5 + 10 * (r 5 / 10 + 1) =
      2 * r 5 + carry r (L - 6) := by
    simpa only [Nat.reduceAdd, Nat.sub_sub, hRL6, hRB5, hRL5,
      Nat.add_zero] using
      next_column_no_overflow r L 5 hi hr.2.2.2.1 hcR0
  exact ⟨hSaved, hU4, three_reverse_one_sixth_low_ports
    (u 5) (v 5) (r 5) (g 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    hUpper hx hy hz hB hC hAB hBC hCG hG5⟩

#print axioms ten_twelve_fifth_ports
#print axioms three_reverse_one_sixth_low_ports
#print axioms physical_ten_twelve_fifth_ports
#print axioms physical_ten_twelve_sixth_low_ports
end P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction
