import P196.Direct196Nongrowth.KFourUnitFourEarlierHighCore

/-!
The SAME Q-11/Z-zero boundary. The three consecutive Q-nine cells and
the actual low/reflected ports force A_i=3. Thus this profile cannot
meet the retained A_i>=4 departure. No ordering conclusion is asserted
without the displayed Q cells; no final-low or orbit premise is assumed.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore

set_option autoImplicit false
set_option Elab.async false

/-- Exact physical consequence of the Q-11 cut. The result retains both
zero Z cells, their true outgoing ports, and the incompatible A value.
All indices are interior consequences of i+1<K, including short widths. -/
theorem eleven_zero_boundary
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hi0 : 0 < i) (hiNext : i + 1 < K)
    (hPrevious : Q (i - 1) = 9)
    (hCurrent : Q i = 9) (hNext : Q (i + 1) = 9)
    (hQLow : carry Q i = 1) (hQBack : carry Q (K - i) = 1)
    (hZLow : carry Z i = 1) (hYLow : carry Y i = 1) :
    Z i = 0 ∧ Z (i + 1) = 0 ∧
    carry Z (i + 1) = 0 ∧ carry Z (K + 1 - (i + 1)) = 0 ∧
    Y i = 1 ∧ Y (i + 1) ≤ 1 ∧
    carry Y (i + 1) = 0 ∧ carry Y (K + 1 - (i + 1)) = 0 ∧
    A i = 3 := by
  have hi : i < K := by omega
  have hPrevRoom : i - 1 < K := by omega
  have hQBound := hRows.w_admissible.2.2.1
  have hZBound := hRows.z_admissible.2.2.1
  have hYBound := hRows.y_admissible.2.2.1
  have hQPrevious := (folded_carry_transition Q K (i - 1)
    hPrevRoom hRows.w_admissible.2.2.2.1).2
  have hPreviousOuter : K - (i - 1) = K - i + 1 := by omega
  have hPreviousInner : K - 1 - (i - 1) = K - i := by omega
  rw [hPreviousOuter, hPreviousInner, hPrevious, hQBack] at hQPrevious
  have hQPreviousBack : carry Q (K - i + 1) = 1 := by
    simpa only [Nat.reduceAdd, Nat.reduceDiv] using hQPrevious
  have hQLowNext : carry Q (i + 1) = 1 := by
    change (Q i + carry Q i) / 10 = 1
    simp only [hCurrent, hQLow, Nat.reduceAdd, Nat.reduceDiv]
  have hQBackward := (folded_carry_transition Q K i hi
    hRows.w_admissible.2.2.2.1).2
  rw [hCurrent, hQBack] at hQBackward
  have hQInnerBit := carry_bounded Q K hQBound (K - 1 - i) (by omega)
  have hQNextIndex : K - (i + 1) = K - 1 - i := by omega
  have hQBackNext : carry Q (K - (i + 1)) = 1 := by
    rw [hQNextIndex]
    omega
  have hWZ := next_column_overflow_interior Q K i hi0 hi
    hRows.w_admissible.2.2.2.1 hRows.w_growth
  rw [hRows.wz_columns i (by omega), hQLowNext, hQPreviousBack,
    hCurrent, hPrevious, hQLow, hQBack] at hWZ
  have hZZero : Z i = 0 := by omega
  have hQLowAfter : carry Q (i + 1 + 1) = 1 := by
    change (Q (i + 1) + carry Q (i + 1)) / 10 = 1
    simp only [hNext, hQLowNext, Nat.reduceAdd, Nat.reduceDiv]
  have hWZNext := next_column_overflow_interior Q K (i + 1)
    (by omega) hiNext hRows.w_admissible.2.2.2.1 hRows.w_growth
  have hNextPreviousBack : K - (i + 1) + 1 = K - i := by omega
  rw [hRows.wz_columns (i + 1) (by omega), hQLowAfter,
    hNextPreviousBack, hQBack, hNext, Nat.add_sub_cancel,
    hCurrent, hQLowNext, hQBackNext] at hWZNext
  have hZNextZero : Z (i + 1) = 0 := by omega
  have hZLowNext : carry Z (i + 1) = 0 := by
    change (Z i + carry Z i) / 10 = 0
    simp only [hZZero, hZLow, Nat.reduceAdd, Nat.reduceDiv]
  have hZLowAfter : carry Z (i + 1 + 1) = 0 := by
    change (Z (i + 1) + carry Z (i + 1)) / 10 = 0
    simp only [hZNextZero, hZLowNext, Nat.reduceAdd, Nat.reduceDiv]
  have hZBackAt := (folded_carry_transition Z (K + 1) i
    (by omega) hRows.z_admissible.2.2.2.1).2
  rw [hZZero] at hZBackAt
  have hZInnerBit := carry_bounded Z (K + 1) hZBound
    (K + 1 - 1 - i) (by omega)
  have hZBackZero : carry Z (K + 1 - i) = 0 := by omega
  have hZBackFollowing := (folded_carry_transition Z (K + 1) (i + 1)
    (by omega) hRows.z_admissible.2.2.2.1).2
  rw [hZNextZero] at hZBackFollowing
  have hZFollowingInnerBit := carry_bounded Z (K + 1) hZBound
    (K + 1 - 1 - (i + 1)) (by omega)
  have hZBackNextZero : carry Z (K + 1 - (i + 1)) = 0 := by omega
  have hZY := next_column_no_overflow Z (K + 1) i
    (by omega) hRows.z_admissible.2.2.2.1 hRows.z_nongrowth
  rw [hRows.zy_columns i (by omega), hZLowNext, hZBackZero,
    hZZero, hZLow] at hZY
  have hInnerAt : K + 1 - 1 - i = K + 1 - (i + 1) := by omega
  rw [hInnerAt, hZBackNextZero] at hZY
  have hYOne : Y i = 1 := by omega
  have hZYNext := next_column_no_overflow Z (K + 1) (i + 1)
    (by omega) hRows.z_admissible.2.2.2.1 hRows.z_nongrowth
  rw [hRows.zy_columns (i + 1) (by omega), hZLowAfter,
    hZBackNextZero, hZNextZero, hZLowNext] at hZYNext
  have hYNextSmall : Y (i + 1) ≤ 1 := by omega
  have hYLowNext : carry Y (i + 1) = 0 := by
    change (Y i + carry Y i) / 10 = 0
    simp only [hYOne, hYLow, Nat.reduceAdd, Nat.reduceDiv]
  have hYBackAt := (folded_carry_transition Y (K + 1) i
    (by omega) hRows.y_admissible.2.2.2.1).2
  rw [hYOne] at hYBackAt
  have hYInnerBit := carry_bounded Y (K + 1) hYBound
    (K + 1 - 1 - i) (by omega)
  have hYBackZero : carry Y (K + 1 - i) = 0 := by omega
  have hYBackFollowing := (folded_carry_transition Y (K + 1) (i + 1)
    (by omega) hRows.y_admissible.2.2.2.1).2
  have hYFollowingInnerBit := carry_bounded Y (K + 1) hYBound
    (K + 1 - 1 - (i + 1)) (by omega)
  have hYBackNextZero : carry Y (K + 1 - (i + 1)) = 0 := by omega
  have hYA := next_column_no_overflow Y (K + 1) i
    (by omega) hRows.y_admissible.2.2.2.1 hRows.y_nongrowth
  rw [hRows.ya_columns i (by omega), hYLowNext, hYBackZero,
    hYOne, hYLow, hInnerAt, hYBackNextZero] at hYA
  have hAThree : A i = 3 := by omega
  exact ⟨hZZero, hZNextZero, hZLowNext, hZBackNextZero,
    hYOne, hYNextSmall, hYLowNext, hYBackNextZero, hAThree⟩

#print axioms eleven_zero_boundary

end Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

