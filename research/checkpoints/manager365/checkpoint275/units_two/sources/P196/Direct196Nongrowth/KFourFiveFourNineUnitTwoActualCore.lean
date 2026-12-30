import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Direct196Nongrowth.KFourThreeIncomingActualClock

/-!
A genuine actual-clock refinement of the units-two five-four-nine row.
Both predecessor growth modes are inspected using exact canonical digits.
The accepted low225 obstruction removes only the corresponding third arm.
The fourth-coordinate alternatives retain both true reflected possibilities.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

private theorem reflected_digit_equation
    (q b : Nat → Nat) (H i : Nat)
    (ha : Admissible H q)
    (hout : ∀ r, r < H → output q r = b r)
    (hi : i < H) :
    b (H - 1 - i) + 10 * carry q (H - i) =
      q i + carry q (H - 1 - i) := by
  have h := column_equation q (H - 1 - i)
  have hindex : H - 1 - i + 1 = H - i := by omega
  have hback : H - 1 - i < H := by omega
  rw [hindex, ← ha.2.2.2.1 i hi, hout (H - 1 - i) hback] at h
  exact h

private theorem nongrowing_unit_two_ports
    (q b : Nat → Nat) (H : Nat)
    (ha : Admissible H q) (hH : 3 ≤ H)
    (hng : carry q H = 0)
    (hout : ∀ r, r < H → output q r = b r)
    (h0 : columnSum b H 0 = 5)
    (h1 : columnSum b H 1 = 4)
    (h2 : columnSum b H 2 = 9)
    (hunit : b 0 = 2)
    (hnot : ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) :
    q 0 = 2 ∧ q 1 = 12 ∧ q 2 = 9 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q (H - 1) = 1 ∧ carry q (H - 2) = 0 ∧
      carry q (H - 3) = 0 ∧
      b 1 = 2 ∧ b 2 = 0 ∧ b (H - 1) = 3 ∧
      b (H - 2) = 2 ∧ b (H - 3) = 9 := by
  have c0 : carry q 0 = 0 := rfl
  have c1 := carry_bounded q H ha.2.2.1 1 (by omega)
  have c2 := carry_bounded q H ha.2.2.1 2 (by omega)
  have c3 := carry_bounded q H ha.2.2.1 3 (by omega)
  have b1 := carry_bounded q H ha.2.2.1 (H - 1) (Nat.sub_le H 1)
  have b2 := carry_bounded q H ha.2.2.1 (H - 2) (Nat.sub_le H 2)
  have b3 := carry_bounded q H ha.2.2.1 (H - 3) (Nat.sub_le H 3)
  have o0 := hout 0 (by omega)
  have o1 := hout 1 (by omega)
  have o2 := hout 2 (by omega)
  have l0 := column_equation q 0
  change output q 0 + 10 * carry q 1 = q 0 + carry q 0 at l0
  rw [o0, c0] at l0
  have r0 := reflected_digit_equation q b H 0 ha hout (by omega)
  simp only [Nat.sub_zero, hng, Nat.mul_zero, Nat.add_zero] at r0
  change b 0 + b (H - 1 - 0) = 5 at h0
  simp only [Nat.sub_zero] at h0
  have hFirstPorts : q 0 = 2 ∧ carry q 1 = 0 ∧
      carry q (H - 1) = 1 ∧ b (H - 1) = 3 := by
    exact ⟨by omega, by omega, by omega, by omega⟩
  have i1 : H - 1 - 1 = H - 2 := by omega
  have l1 := column_equation q 1
  change output q 1 + 10 * carry q 2 = q 1 + carry q 1 at l1
  rw [o1, hFirstPorts.2.1] at l1
  have r1 := reflected_digit_equation q b H 1 ha hout (by omega)
  rw [i1, hFirstPorts.2.2.1] at r1
  change b 1 + b (H - 1 - 1) = 4 at h1
  rw [i1] at h1
  have hSecondPorts : q 1 = 12 ∧ carry q 2 = 1 ∧
      carry q (H - 2) = 0 ∧ b 1 = 2 ∧ b (H - 2) = 2 := by
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have i2 : H - 1 - 2 = H - 3 := by omega
  have l2 := column_equation q 2
  change output q 2 + 10 * carry q 3 = q 2 + carry q 2 at l2
  rw [o2, hSecondPorts.2.1] at l2
  have r2 := reflected_digit_equation q b H 2 ha hout (by omega)
  rw [i2, hSecondPorts.2.2.1] at r2
  change b 2 + b (H - 1 - 2) = 9 at h2
  rw [i2] at h2
  have nextCarry : carry q 3 = 1 := by
    by_cases hc : carry q 3 = 0
    · have hFive : b 2 = 5 := by omega
      exact False.elim (hnot ⟨hunit, hSecondPorts.2.2.2.1, hFive⟩)
    · omega
  exact ⟨hFirstPorts.1, hSecondPorts.1, by omega,
    hFirstPorts.2.1, hSecondPorts.2.1, nextCarry,
    hFirstPorts.2.2.1, hSecondPorts.2.2.1, by omega,
    hSecondPorts.2.2.2.1, by omega, hFirstPorts.2.2.2,
    hSecondPorts.2.2.2.2, by omega⟩

private theorem nongrowing_unit_two_fourth
    (q b : Nat → Nat) (H : Nat)
    (ha : Admissible H q) (hH : 4 ≤ H)
    (hout : ∀ r, r < H → output q r = b r)
    (hlow : carry q 3 = 1) (hback : carry q (H - 3) = 0) :
    q 3 ≤ 9 ∧ carry q (H - 4) ≤ 1 ∧
      ((q 3 ≤ 8 ∧ carry q 4 = 0 ∧ b 3 = q 3 + 1 ∧
          b (H - 4) = q 3 + carry q (H - 4) ∧
          columnSum b H 3 = 2 * q 3 + 1 + carry q (H - 4)) ∨
       (q 3 = 9 ∧ carry q 4 = 1 ∧ carry q (H - 4) = 0 ∧
          b 3 = 0 ∧ b (H - 4) = 9 ∧ columnSum b H 3 = 9)) := by
  have hC4 := carry_bounded q H ha.2.2.1 4 (by omega)
  have hB4 := carry_bounded q H ha.2.2.1 (H - 4) (Nat.sub_le H 4)
  have o3 := hout 3 (by omega)
  have oBack := hout (H - 4) (by omega)
  have d3 : b 3 ≤ 9 := by
    rw [← o3]
    exact output_bounded q 3
  have dBack : b (H - 4) ≤ 9 := by
    rw [← oBack]
    exact output_bounded q (H - 4)
  have l3 := column_equation q 3
  change output q 3 + 10 * carry q 4 = q 3 + carry q 3 at l3
  rw [o3, hlow] at l3
  have i3 : H - 1 - 3 = H - 4 := by omega
  have r3 := reflected_digit_equation q b H 3 ha hout (by omega)
  rw [i3, hback] at r3
  have hPair : columnSum b H 3 = b 3 + b (H - 4) := by
    simp only [columnSum, reflected, i3]
  have hq : q 3 ≤ 9 := by omega
  refine ⟨hq, hB4, ?_⟩
  by_cases hNine : q 3 = 9
  · right
    exact ⟨hNine, by omega, by omega, by omega, by omega, by omega⟩
  · left
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem actual_five_four_nine_unit_two_incoming
    (k W : Nat) (b : Nat → Nat) (hk : 3 ≤ k)
    (hb : Canonical (orbit 196 k) b W)
    (h0 : columnSum b W 0 = 5)
    (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9)
    (hunit : b 0 = 2) :
    ∃ (a : Nat → Nat) (H : Nat),
      Canonical (orbit 196 (k - 1)) a H ∧
      step (orbit 196 (k - 1)) = orbit 196 k ∧
      SameIncomingDigits a b H W ∧ H = W ∧ 4 ≤ H ∧
      carry (columnSum a H) H = 0 ∧
      (columnSum a H 0 = 2 ∧ columnSum a H 1 = 12 ∧ columnSum a H 2 = 9 ∧
        carry (columnSum a H) 1 = 0 ∧ carry (columnSum a H) 2 = 1 ∧
        carry (columnSum a H) 3 = 1 ∧
        carry (columnSum a H) (H - 1) = 1 ∧
        carry (columnSum a H) (H - 2) = 0 ∧
        carry (columnSum a H) (H - 3) = 0 ∧
        b 1 = 2 ∧ b 2 = 0 ∧ b (W - 1) = 3 ∧
        b (W - 2) = 2 ∧ b (W - 3) = 9) ∧
      (columnSum a H 3 ≤ 9 ∧ carry (columnSum a H) (H - 4) ≤ 1 ∧
        ((columnSum a H 3 ≤ 8 ∧ carry (columnSum a H) 4 = 0 ∧
            b 3 = columnSum a H 3 + 1 ∧
            b (W - 4) = columnSum a H 3 + carry (columnSum a H) (H - 4) ∧
            columnSum b W 3 = 2 * columnSum a H 3 + 1 +
              carry (columnSum a H) (H - 4)) ∨
         (columnSum a H 3 = 9 ∧ carry (columnSum a H) 4 = 1 ∧
            carry (columnSum a H) (H - 4) = 0 ∧
            b 3 = 0 ∧ b (W - 4) = 9 ∧ columnSum b W 3 = 9))) := by
  have hnot :=
    Direct196Nongrowth.KFourThreeIncomingActualClock.actual_clock_sum549_not_low225
      k W b hk hb h0 h1 h2
  obtain ⟨d, L, hd, hlower, _hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds k
  have hWL : W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) b W hb).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 k) d L hd)
  have hW : 4 ≤ W := by omega
  clear hWL
  have hTop : b (W - 1) = 3 := by
    have hPair : b 0 + b (W - 1) = 5 := by
      simpa only [columnSum, reflected, Nat.sub_zero] using h0
    omega
  obtain ⟨a, H, ha⟩ :=
    canonical_exists (orbit 196 (k - 1)) (orbit_positive 196 (by decide) (k - 1))
  have hclock : k - 1 + 1 = k := by omega
  have hStep : step (orbit 196 (k - 1)) = orbit 196 k := by
    simpa only [hclock] using
      (show step (orbit 196 (k - 1)) = orbit 196 (k - 1 + 1) from rfl)
  have hMap := canonical_step_digits
    (orbit 196 (k - 1)) (orbit 196 k) H W a b ha hb hStep
  rcases hMap.digits with ⟨hng, hWidth, hDigits⟩ | ⟨hGrow, hWidth, hDigits⟩
  · subst W
    have hAd : Admissible H (columnSum a H) :=
      NormalizationBridge.canonical_admissible _ _ _ ha
    have hPorts := nongrowing_unit_two_ports
      (columnSum a H) b H hAd (by omega) hng hDigits h0 h1 h2 hunit hnot
    have hSaved := hPorts
    rcases hPorts with ⟨_hQ0, _hQ1, _hQ2, _hC1, _hC2, hC3,
      _hB1, _hB2, hB3, _hD1, _hD2, _hTop, _hFar1, _hFar2⟩
    have hFourth := nongrowing_unit_two_fourth
      (columnSum a H) b H hAd hW hDigits hC3 hB3
    exact ⟨a, H, ha, hStep, hMap, rfl, hW, hng, hSaved, hFourth⟩
  · have hLast := hDigits H (by omega)
    have hOne : b H = 1 := by
      have h : (1 : Nat) = b H := by
        simpa only [extended, Nat.lt_irrefl, if_false, hGrow] using hLast
      exact h.symm
    have hindex : W - 1 = H := by omega
    rw [hindex] at hTop
    omega

#print axioms actual_five_four_nine_unit_two_incoming

end Direct196Nongrowth.KFourFiveFourNineUnitTwoActualCore
