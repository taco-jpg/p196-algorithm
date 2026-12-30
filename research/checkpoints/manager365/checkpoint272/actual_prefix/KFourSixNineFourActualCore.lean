import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming

/-!
A uniform restriction on the SAME canonical actual196 row with paired prefix
6, 9, 4. The genuine predecessor is obtained internally. Its nongrowing mode
is excluded by the accepted actual [3,4] third-coordinate profile; its growing
mode bounds the fourth output by 11 using true reflected column equations.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourSixNineFourActualCore

open Lychrel196 DecimalDigits FoldedDecimal
open OverflowCarryNormalization
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

private theorem reflected_column_equation
    (q : Nat → Nat) (H i : Nat) (ha : Admissible H q) (hi : i < H) :
    output q (H - 1 - i) + 10 * carry q (H - i) =
      q i + carry q (H - 1 - i) := by
  have h := column_equation q (H - 1 - i)
  have hindex : H - 1 - i + 1 = H - i := by omega
  rw [hindex, ← ha.2.2.2.1 i hi] at h
  exact h

private theorem nongrowing_six_nine_four_predecessor_ports
    (q : Nat → Nat) (H : Nat)
    (ha : Admissible H q) (hH : 3 ≤ H)
    (hmode : carry q H = 0)
    (h0 : nextColumns q H 0 = 6)
    (h1 : nextColumns q H 1 = 9)
    (h2 : nextColumns q H 2 = 4) :
    q 0 = 3 ∧ q 1 = 4 ∧ q 2 = 12 ∧
      carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
      carry q (H - 1) = 0 ∧ carry q (H - 2) = 1 ∧
      carry q (H - 3) = 0 := by
  have c0 : carry q 0 = 0 := rfl
  have b1 := carry_bounded q H ha.2.2.1 (H - 1) (Nat.sub_le H 1)
  have b2 := carry_bounded q H ha.2.2.1 (H - 2) (Nat.sub_le H 2)
  have b3 := carry_bounded q H ha.2.2.1 (H - 3) (Nat.sub_le H 3)
  have l1 := carry_bounded q H ha.2.2.1 1 (by omega)
  have l2 := carry_bounded q H ha.2.2.1 2 (by omega)
  have l3 := carry_bounded q H ha.2.2.1 3 (by omega)
  have ix1 : H - 1 - 1 = H - 2 := by omega
  have ix2 : H - 1 - 2 = H - 3 := by omega
  have high0 := reflected_column_equation q H 0 ha (by omega)
  have high1 := reflected_column_equation q H 1 ha (by omega)
  have high2 := reflected_column_equation q H 2 ha (by omega)
  simp only [Nat.sub_zero, hmode, Nat.mul_zero, Nat.add_zero] at high0
  simp only [ix1] at high1
  simp only [ix2] at high2
  have out0 := output_bounded q (H - 1)
  have out1 := output_bounded q (H - 2)
  have low0 := column_equation q 0
  have low1 := column_equation q 1
  have low2 := column_equation q 2
  simp only [Nat.reduceAdd, c0, Nat.add_zero] at low0
  simp only [Nat.reduceAdd] at low1 low2
  have cell0 := next_column_no_overflow q H 0 (by omega) ha.2.2.2.1 hmode
  have cell1 := next_column_no_overflow q H 1 (by omega) ha.2.2.2.1 hmode
  have cell2 := next_column_no_overflow q H 2 (by omega) ha.2.2.2.1 hmode
  simp only [h0, Nat.reduceAdd, Nat.sub_zero, hmode, c0, Nat.add_zero] at cell0
  simp only [h1, Nat.reduceAdd, ix1] at cell1
  simp only [h2, Nat.reduceAdd, ix2] at cell2
  have first : q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (H - 1) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have second : q 1 = 4 ∧ carry q 2 = 0 ∧ carry q (H - 2) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have third : q 2 = 12 ∧ carry q 3 = 1 ∧ carry q (H - 3) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> omega
  exact ⟨first.1, second.1, third.1, first.2.1, second.2.1, third.2.1,
    first.2.2, second.2.2, third.2.2⟩

private theorem growing_six_nine_four_predecessor_ports
    (q : Nat → Nat) (H : Nat)
    (ha : Admissible H q) (hH : 4 ≤ H)
    (hmode : carry q H = 1)
    (h0 : nextColumns q H 0 = 6)
    (h1 : nextColumns q H 1 = 9)
    (h2 : nextColumns q H 2 = 4) :
    q 0 = 15 ∧ carry q 1 = 1 ∧
      q 1 = 3 + 9 * carry q (H - 1) ∧
      carry q 2 = carry q (H - 1) ∧
      q 2 = 1 + 9 * carry q (H - 2) ∧
      carry q 3 = carry q (H - 2) ∧
      nextColumns q H 3 ≤ 11 := by
  have b1 := carry_bounded q H ha.2.2.1 (H - 1) (Nat.sub_le H 1)
  have b2 := carry_bounded q H ha.2.2.1 (H - 2) (Nat.sub_le H 2)
  have b3 := carry_bounded q H ha.2.2.1 (H - 3) (Nat.sub_le H 3)
  have l1 := carry_bounded q H ha.2.2.1 1 (by omega)
  have l2 := carry_bounded q H ha.2.2.1 2 (by omega)
  have l3 := carry_bounded q H ha.2.2.1 3 (by omega)
  have ix1 : H - 1 - 1 = H - 2 := by omega
  have ix2 : H - 1 - 2 = H - 3 := by omega
  have hi1 : H - 1 + 1 = H := by omega
  have hi2 : H - 2 + 1 = H - 1 := by omega
  have hi3 : H - 3 + 1 = H - 2 := by omega
  have high0 := reflected_column_equation q H 0 ha (by omega)
  have high1 := reflected_column_equation q H 1 ha (by omega)
  have high2 := reflected_column_equation q H 2 ha (by omega)
  simp only [Nat.sub_zero, hmode, Nat.mul_one] at high0
  simp only [ix1] at high1
  simp only [ix2] at high2
  have out1 := output_bounded q (H - 2)
  have out2 := output_bounded q (H - 3)
  have cell0 := next_column_overflow_outer q H (by omega) hmode
  simp only [h0] at cell0
  have first : q 0 = 15 ∧ carry q 1 = 1 := by
    exact ⟨by omega, by omega⟩
  have cell1 := next_column_overflow_interior q H 1 (by decide) (by omega)
    ha.2.2.2.1 hmode
  simp only [h1, Nat.reduceAdd, Nat.reduceSub, hi1, hmode,
    first.1, first.2] at cell1
  have second :
      q 1 = 3 + 9 * carry q (H - 1) ∧ carry q 2 = carry q (H - 1) := by
    exact ⟨by omega, by omega⟩
  have cell2 := next_column_overflow_interior q H 2 (by decide) (by omega)
    ha.2.2.2.1 hmode
  simp only [h2, Nat.reduceAdd, Nat.reduceSub, hi2, second.1, second.2] at cell2
  have third :
      q 2 = 1 + 9 * carry q (H - 2) ∧ carry q 3 = carry q (H - 2) := by
    exact ⟨by omega, by omega⟩
  have cell3 := next_column_overflow_interior q H 3 (by decide) (by omega)
    ha.2.2.2.1 hmode
  simp only [Nat.reduceAdd, Nat.reduceSub, hi3, third.1, third.2] at cell3
  have low3 := column_equation q 3
  simp only [Nat.reduceAdd, third.2] at low3
  have out3 := output_bounded q 3
  have fourth : nextColumns q H 3 ≤ 11 := by omega
  exact ⟨first.1, first.2, second.1, second.2, third.1, third.2, fourth⟩

private theorem actual_three_four_third_le_ten
    (n H : Nat) (u : Nat → Nat)
    (hu : Canonical (orbit 196 n) u H) (hH : 6 ≤ H)
    (h0 : columnSum u H 0 = 3) (h1 : columnSum u H 1 = 4) :
    columnSum u H 2 ≤ 10 := by
  obtain ⟨_earlier, p, N, _hp, _ha, _room, _growth, _width, _widthSub,
    _smaller, _next, _columns, a, c, e, _aBound, _cBound, _eBound,
    _aPort, _cPort, _ePort, _source, _low, _back,
    _emitTwo, _emitThree, _reverse, hCases⟩ :=
    _root_.P196.Actual196NongrowthAdjacency.ThreeFourUniformIncoming.actual196_three_four_growing_profile
      n H u hu hH h0 h1
  rcases hCases with h | h | h <;> have value := h.1 <;> omega

theorem actual_six_nine_four_fourth_le_eleven
    (n K : Nat) (v : Nat → Nat)
    (hv : Canonical (orbit 196 n) v K) (hK : 7 ≤ K)
    (h0 : columnSum v K 0 = 6)
    (h1 : columnSum v K 1 = 9)
    (h2 : columnSum v K 2 = 4) :
    columnSum v K 3 ≤ 11 := by
  obtain ⟨d, L, hd, _lower, upper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds n
  have hKL : K = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 n) v K hv).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical (orbit 196 n) d L hd)
  have hn : 0 < n := by omega
  obtain ⟨u, H, hu⟩ :=
    canonical_exists (orbit 196 (n - 1)) (orbit_positive 196 (by decide) (n - 1))
  have hnStep : n - 1 + 1 = n := by omega
  have hStep : step (orbit 196 (n - 1)) = orbit 196 n := by
    simpa only [hnStep] using
      (show step (orbit 196 (n - 1)) = orbit 196 (n - 1 + 1) from rfl)
  have hMap := canonical_step_digits
    (orbit 196 (n - 1)) (orbit 196 n) H K u v hu hv hStep
  let q := columnSum u H
  have ha : Admissible H q := NormalizationBridge.canonical_admissible _ _ _ hu
  have image0 : nextColumns q H 0 = 6 := (hMap.columns 0 (by omega)).trans h0
  have image1 : nextColumns q H 1 = 9 := (hMap.columns 1 (by omega)).trans h1
  have image2 : nextColumns q H 2 = 4 := (hMap.columns 2 (by omega)).trans h2
  rcases hMap.digits with ⟨hmode, hWidth, _digits⟩ | ⟨hmode, hWidth, _digits⟩
  · have hH : 7 ≤ H := by omega
    have ports := nongrowing_six_nine_four_predecessor_ports
      q H ha (by omega) hmode image0 image1 image2
    have bound := actual_three_four_third_le_ten
      (n - 1) H u hu (by omega) ports.1 ports.2.1
    have third : columnSum u H 2 = 12 := ports.2.2.1
    omega
  · have hH : 6 ≤ H := by omega
    have ports := growing_six_nine_four_predecessor_ports
      q H ha (by omega) hmode image0 image1 image2
    have bound : nextColumns q H 3 ≤ 11 := ports.2.2.2.2.2.2
    change nextColumns (columnSum u H) H 3 ≤ 11 at bound
    rw [hMap.columns 3 (by omega)] at bound
    exact bound

#print axioms actual_six_nine_four_fourth_le_eleven

end Direct196Nongrowth.KFourSixNineFourActualCore
