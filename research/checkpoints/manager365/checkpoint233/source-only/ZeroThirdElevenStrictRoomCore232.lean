import P196.Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore

/-!
The SAME Q11 boundary at the adjacent first high.
This is a source-only candidate: no Lean, PREPARE, or native invocation.
The two alternatives are derived by the displayed row equations and
true carry bounds. No finite-state enumeration is used in the proof.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdElevenAdjacentCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

structure ElevenAdjacentPorts
    (P Q Z Y A B G E : Nat → Nat) (K V U j : Nat) : Prop where
  current_q : Q j = 9
  current_z : Z j = 0
  current_y : Y j = 1
  current_a : A j = 4
  current_e : E j = 0
  next_e : E (j + 1) = 0
  q_next_low : carry Q (j + 1) = 1
  q_next_back : carry Q (K - (j + 1)) = 1
  z_next_low : carry Z (j + 1) = 0
  z_next_back : carry Z (K + 1 - (j + 1)) = 0
  z_after_low : carry Z (j + 1 + 1) = 0
  y_next_low : carry Y (j + 1) = 0
  y_next_back : carry Y (K + 1 - (j + 1)) = 1
  zero_next : ZeroNext A B G E V U j
  reverse_cut : ReverseNineCut A B G V U (j + 1 + 1)
  final_low : LowWordContext E (U + 1)
  strict_room : 2 * (j + 1) + 1 < K
  cells :
    (P (j + 1) = 16 ∧ Q (j + 1) = 13 ∧
      Z (j + 1) = 4 ∧ Y (j + 1) = 9 ∧
      carry P (K - 1 - (j + 1)) = 1 ∧
      carry Z (K + 1 - 1 - (j + 1)) = 1 ∧
      carry Y (j + 1 + 1) = 0 ∧
      carry Y (K + 1 - 1 - (j + 1)) = 1) ∨
    (P (j + 1) = 18 ∧ Q (j + 1) = 16 ∧
      Z (j + 1) = 7 ∧ Y (j + 1) = 14 ∧
      carry P (K - 1 - (j + 1)) = 0 ∧
      carry Z (K + 1 - 1 - (j + 1)) = 0 ∧
      carry Y (j + 1 + 1) = 1 ∧
      carry Y (K + 1 - 1 - (j + 1)) = 1)

/-- The old retained zero-following clause is explicit. It is supplied
by RetainedDepartureAt in the original29 attachment, not added there.
The conclusion preserves actual final_low and the exact reverse cut. -/
theorem eleven_adjacent_ports
    (P Q Z Y A B G E : Nat → Nat) (K V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 (j + 1))
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U j)
    (hVK : V = K + 1) (hj : 3 ≤ j)
    (hPrevious : Q (j - 1) = 9)
    (hQLow : carry Q j = 1) (hQBack : carry Q (K - j) = 1)
    (hZLow : carry Z j = 1) (hYLow : carry Y j = 1)
    (hZeroFollow : E j = 0 → E (j + 1) = 0) :
    ElevenAdjacentPorts P Q Z Y A B G E K V U j := by
  have hNextRoom := hFirst.valid
  have hjRoom : j < K := by omega
  have hOdd : Q (j - 1) % 2 = 1 := by rw [hPrevious]
  have hCurrent := first_high_odd_locks_suffix P Q Z Y A K 3 (j + 1)
    (j - 1) j hRows hFirst (by omega) hOdd (by omega) (by omega)
  have hPBound := hRows.p_admissible.2.2.1
  have hQBound := hRows.w_admissible.2.2.1
  have hZBound := hRows.z_admissible.2.2.1
  have hYBound := hRows.y_admissible.2.2.1

  have hQPrevious := (folded_carry_transition Q K (j - 1)
    (by omega) hRows.w_admissible.2.2.2.1).2
  have hPreviousOuter : K - (j - 1) = K - j + 1 := by omega
  have hPreviousInner : K - 1 - (j - 1) = K - j := by omega
  rw [hPreviousOuter, hPreviousInner, hPrevious, hQBack] at hQPrevious
  have hQPreviousBack : carry Q (K - j + 1) = 1 := by
    simpa only [Nat.reduceAdd, Nat.reduceDiv] using hQPrevious
  have hQLowNext : carry Q (j + 1) = 1 := by
    change (Q j + carry Q j) / 10 = 1
    simp only [hCurrent, hQLow, Nat.reduceAdd, Nat.reduceDiv]
  have hQBackward := (folded_carry_transition Q K j hjRoom
    hRows.w_admissible.2.2.2.1).2
  rw [hCurrent, hQBack] at hQBackward
  have hQInnerBit := carry_bounded Q K hQBound (K - 1 - j) (by omega)
  have hQNextIndex : K - (j + 1) = K - 1 - j := by omega
  have hQBackNext : carry Q (K - (j + 1)) = 1 := by
    rw [hQNextIndex]
    omega
  have hWZ := next_column_overflow_interior Q K j (by omega) hjRoom
    hRows.w_admissible.2.2.2.1 hRows.w_growth
  rw [hRows.wz_columns j (by omega), hQLowNext, hQPreviousBack,
    hCurrent, hPrevious, hQLow, hQBack] at hWZ
  have hZZero : Z j = 0 := by omega

  have hPair := hFirst.pair
  rw [hRows.pw_columns (j + 1) hNextRoom] at hPair
  have hQNextUpper := hFirst.pair_bound
  rw [hRows.pw_columns (j + 1) hNextRoom] at hQNextUpper
  have hPNextLower := hFirst.large
  have hPNextUpper := hPBound (j + 1) hNextRoom
  have hPAfterBit := carry_bounded P K hPBound
    (K - 1 - (j + 1)) (by omega)
  have hQFollowingBack := (folded_carry_transition Q K (j + 1)
    hNextRoom hRows.w_admissible.2.2.2.1).2
  rw [hQBackNext] at hQFollowingBack
  have hQAfterBit := carry_bounded Q K hQBound
    (K - 1 - (j + 1)) (by omega)
  have hQNextLower : 9 ≤ Q (j + 1) := by omega
  have hQLowAfter : carry Q (j + 1 + 1) = 1 := by
    change (Q (j + 1) + carry Q (j + 1)) / 10 = 1
    rw [hQLowNext]
    omega
  have hWZNext := next_column_overflow_interior Q K (j + 1)
    (by omega) hNextRoom hRows.w_admissible.2.2.2.1 hRows.w_growth
  have hNextOuter : K - (j + 1) + 1 = K - j := by omega
  have hNextPrevious : j + 1 - 1 = j := by omega
  rw [hRows.wz_columns (j + 1) (by omega), hNextOuter, hNextPrevious,
    hQLowAfter, hQBack, hCurrent, hQLowNext, hQBackNext] at hWZNext
  have hZNextUpper : Z (j + 1) ≤ 8 := by omega

  have hZLowNext : carry Z (j + 1) = 0 := by
    change (Z j + carry Z j) / 10 = 0
    simp only [hZZero, hZLow, Nat.reduceAdd, Nat.reduceDiv]
  have hZLowAfter : carry Z (j + 1 + 1) = 0 := by
    change (Z (j + 1) + carry Z (j + 1)) / 10 = 0
    rw [hZLowNext]
    omega
  have hZBackAt := (folded_carry_transition Z (K + 1) j
    (by omega) hRows.z_admissible.2.2.2.1).2
  rw [hZZero] at hZBackAt
  have hZInnerBit := carry_bounded Z (K + 1) hZBound
    (K + 1 - 1 - j) (by omega)
  have hZBackZero : carry Z (K + 1 - j) = 0 := by omega
  have hZFollowingBack := (folded_carry_transition Z (K + 1) (j + 1)
    (by omega) hRows.z_admissible.2.2.2.1).2
  have hZAfterBit := carry_bounded Z (K + 1) hZBound
    (K + 1 - 1 - (j + 1)) (by omega)
  have hZBackNextZero : carry Z (K + 1 - (j + 1)) = 0 := by omega
  have hZY := next_column_no_overflow Z (K + 1) j
    (by omega) hRows.z_admissible.2.2.2.1 hRows.z_nongrowth
  rw [hRows.zy_columns j (by omega), hZLowNext, hZBackZero,
    hZZero, hZLow] at hZY
  have hInnerAt : K + 1 - 1 - j = K + 1 - (j + 1) := by omega
  rw [hInnerAt, hZBackNextZero] at hZY
  have hYOne : Y j = 1 := by omega
  have hYLowNext : carry Y (j + 1) = 0 := by
    change (Y j + carry Y j) / 10 = 0
    simp only [hYOne, hYLow, Nat.reduceAdd, Nat.reduceDiv]
  have hYBackAt := (folded_carry_transition Y (K + 1) j
    (by omega) hRows.y_admissible.2.2.2.1).2
  rw [hYOne] at hYBackAt
  have hYInnerBit := carry_bounded Y (K + 1) hYBound
    (K + 1 - 1 - j) (by omega)
  have hYBackZero : carry Y (K + 1 - j) = 0 := by omega
  have hYNextBit := carry_bounded Y (K + 1) hYBound
    (K + 1 - (j + 1)) (by omega)
  have hYA := next_column_no_overflow Y (K + 1) j
    (by omega) hRows.y_admissible.2.2.2.1 hRows.y_nongrowth
  rw [hRows.ya_columns j (by omega), hYLowNext, hYBackZero,
    hYOne, hYLow, hInnerAt] at hYA
  have hALower := hD.incoming_lower
  have hAFour : A j = 4 := by omega
  have hYBackNextOne : carry Y (K + 1 - (j + 1)) = 1 := by omega

  have hEmit := hD.emitted_balance
  rw [hAFour] at hEmit
  have hBNextBit := backCarry_bounded B U (j + 1)
    hC.outgoing.source_admissible.2.2.1
  have hEZero : E j = 0 := by omega
  have hZeroNext := zero_departure_next A B G E V U j hC hD
    (by omega) hEZero
  have hENextZero := hZeroFollow hEZero
  have hReverse := hZeroNext.reverse_entry hENextZero
  have hANextNine := hZeroNext.incoming_next
  have hStrictRoom : 2 * (j + 1) + 1 < K := by
    have hHalf := hFirst.half
    have hLow := hZeroNext.incoming_low_after
    have hBack := hZeroNext.incoming_back_after
    change carry A (V - (j + 1 + 1)) = 1 at hBack
    have hNotCentre : K ≠ 2 * (j + 1) + 1 := by
      intro hCentre
      have hIndex : V - (j + 1 + 1) = j + 1 + 1 := by omega
      rw [hIndex, hLow] at hBack
      omega
    omega

  have hZYNext := next_column_no_overflow Z (K + 1) (j + 1)
    (by omega) hRows.z_admissible.2.2.2.1 hRows.z_nongrowth
  rw [hRows.zy_columns (j + 1) (by omega), hZLowAfter,
    hZBackNextZero, hZLowNext] at hZYNext
  have hYNextUpper : Y (j + 1) ≤ 17 := by omega
  have hYAfterBit := carry_bounded Y (K + 1) hYBound
    (K + 1 - 1 - (j + 1)) (by omega)
  have hYLowAfter : carry Y (j + 1 + 1) = Y (j + 1) / 10 := by
    change (Y (j + 1) + carry Y (j + 1)) / 10 = Y (j + 1) / 10
    rw [hYLowNext, Nat.add_zero]
  have hYANext := next_column_no_overflow Y (K + 1) (j + 1)
    (by omega) hRows.y_admissible.2.2.2.1 hRows.y_nongrowth
  rw [hRows.ya_columns (j + 1) (by omega), hANextNine,
    hYBackNextOne, hYLowNext] at hYANext

  have hCells :
      (P (j + 1) = 16 ∧ Q (j + 1) = 13 ∧
        Z (j + 1) = 4 ∧ Y (j + 1) = 9 ∧
        carry P (K - 1 - (j + 1)) = 1 ∧
        carry Z (K + 1 - 1 - (j + 1)) = 1 ∧
        carry Y (j + 1 + 1) = 0 ∧
        carry Y (K + 1 - 1 - (j + 1)) = 1) ∨
      (P (j + 1) = 18 ∧ Q (j + 1) = 16 ∧
        Z (j + 1) = 7 ∧ Y (j + 1) = 14 ∧
        carry P (K - 1 - (j + 1)) = 0 ∧
        carry Z (K + 1 - 1 - (j + 1)) = 0 ∧
        carry Y (j + 1 + 1) = 1 ∧
        carry Y (K + 1 - 1 - (j + 1)) = 1) := by
    by_cases hYSmall : Y (j + 1) ≤ 9
    · have hYDiv : Y (j + 1) / 10 = 0 := by omega
      left
      exact ⟨by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
    · have hYDiv : Y (j + 1) / 10 = 1 := by omega
      right
      exact ⟨by omega, by omega, by omega, by omega,
        by omega, by omega, by omega, by omega⟩
  exact {
    current_q := hCurrent
    current_z := hZZero
    current_y := hYOne
    current_a := hAFour
    current_e := hEZero
    next_e := hENextZero
    q_next_low := hQLowNext
    q_next_back := hQBackNext
    z_next_low := hZLowNext
    z_next_back := hZBackNextZero
    z_after_low := hZLowAfter
    y_next_low := hYLowNext
    y_next_back := hYBackNextOne
    zero_next := hZeroNext
    reverse_cut := hReverse
    final_low := hC.final_low
    strict_room := hStrictRoom
    cells := hCells
  }

#print axioms ElevenAdjacentPorts
#print axioms eleven_adjacent_ports

end Direct196Nongrowth.KFourUnitFourZeroThirdElevenAdjacentCore
