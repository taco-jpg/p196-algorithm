import P196.Direct196Nongrowth.KFourUnitFourReflectedMinimumCore

/-!
Uniform order information from the SAME FirstHighCut 和 full Q reflection.
This module adds no selected source bit, prefix automaton, or room premise
to the existing actual interface. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourReflectedMinimumCore

set_option autoImplicit false
set_option Elab.async false

/-- An odd Q coefficient in the low P prefix forces the reflected inner
P carry to one. The existing reflected-suffix theorem then fixes every
later Q coefficient before the SAME first high. -/
theorem first_high_odd_locks_suffix
    (P Q Z Y A : Nat → Nat) (K a m i j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hi : i < m) (hOdd : Q i % 2 = 1)
    (hij : i < j) (hjm : j < m) :
    Q j = 9 := by
  have hiK : i < K := Nat.lt_trans hi hFirst.valid
  have hLow := hFirst.low_carries i (by omega)
  have hNext := hFirst.low_carries (i + 1) (by omega)
  have hBit := carry_bounded P K hR.p_admissible.2.2.1
    (K - 1 - i) (by omega)
  have hEquation := next_column_no_overflow P K i hiK
    hR.p_admissible.2.2.2.1 hR.p_nongrowth
  rw [hR.pw_columns i hiK, hLow, hNext] at hEquation
  have hInner : carry P (K - 1 - i) = 1 := by omega
  have hIndex : K - (i + 1) = K - 1 - i := by omega
  have hBack : carry P (K - (i + 1)) = 1 := by
    rw [hIndex]
    exact hInner
  have hSuffix := first_high_reflected_suffix P Q Z Y A K a m (i + 1)
    hR hFirst hBack
  exact (hSuffix j (by omega) hjm).2.1

/-- Full Q reflection reverses the preceding prefix restriction.
All indices remain indices of the supplied Q row. -/
theorem first_high_reflected_odd_locks_prefix
    (P Q Z Y A : Nat → Nat) (K a m i j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hi : i < K) (hj : j < K) (hji : j < i)
    (hRight : K - 1 - m < j) (hOdd : Q i % 2 = 1) :
    Q j = 9 := by
  have hmK := hFirst.valid
  have hMirrorI : K - 1 - i < m := by omega
  have hMirrorJ : K - 1 - j < m := by omega
  have hMirrorOrder : K - 1 - i < K - 1 - j := by omega
  have hReflectI := hR.w_admissible.2.2.2.1 i hi
  have hReflectJ := hR.w_admissible.2.2.2.1 j hj
  have hOddMirror : Q (K - 1 - i) % 2 = 1 := by
    rw [← hReflectI]
    exact hOdd
  have hNine := first_high_odd_locks_suffix P Q Z Y A K a m
    (K - 1 - i) (K - 1 - j) hR hFirst hMirrorI hOddMirror
    hMirrorOrder hMirrorJ
  exact hReflectJ.trans hNine

/-- Two adjacent departures from the nine suffix locate the SAME
first high and its reflected location. Equality is retained. -/
theorem first_high_turn_bounds
    (P Q Z Y A : Nat → Nat) (K a m i : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m) (hi : i + 1 < K) :
    (Q i % 2 = 1 → Q (i + 1) ≠ 9 → m ≤ i + 1) ∧
    (Q i ≠ 9 → Q (i + 1) % 2 = 1 → i + m + 1 ≤ K) := by
  constructor
  · intro hOdd hNotNine
    by_cases hBound : m ≤ i + 1
    · exact hBound
    · have hNextBefore : i + 1 < m := by omega
      have hNine := first_high_odd_locks_suffix P Q Z Y A K a m
        i (i + 1) hR hFirst (by omega) hOdd (by omega) hNextBefore
      exact False.elim (hNotNine hNine)
  · intro hNotNine hOdd
    by_cases hBound : i + m + 1 ≤ K
    · exact hBound
    · have hmK := hFirst.valid
      have hRight : K - 1 - m < i := by omega
      have hNine := first_high_reflected_odd_locks_prefix P Q Z Y A K a m
        (i + 1) i hR hFirst hi (by omega) (by omega) hRight hOdd
      exact False.elim (hNotNine hNine)

/-- This statement uses the first three Q coefficients of the recorded
four-edge witness. No completion to an actual symmetric tuple is claimed. -/
theorem four_edge_q_window_location
    (P Q Z Y A : Nat → Nat) (K a m b : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m) (hRoom : b + 2 < K)
    (hQ0 : Q b = 9) (hQ1 : Q (b + 1) = 0)
    (hQ2 : Q (b + 2) = 9) :
    m ≤ b + 1 ∧ b + m + 2 ≤ K := by
  have hFirstTurn := first_high_turn_bounds P Q Z Y A K a m b
    hR hFirst (by omega)
  have hOdd0 : Q b % 2 = 1 := by rw [hQ0]
  have hNot1 : Q (b + 1) ≠ 9 := by rw [hQ1]; decide
  have hLeft := hFirstTurn.1 hOdd0 hNot1
  have hSecondTurn := first_high_turn_bounds P Q Z Y A K a m (b + 1)
    hR hFirst (by omega)
  have hOdd2 : Q (b + 1 + 1) % 2 = 1 := by
    have h : Q (b + 2) % 2 = 1 := by rw [hQ2]
    simpa only [Nat.add_assoc, Nat.reduceAdd] using h
  have hRight := hSecondTurn.2 hNot1 hOdd2
  exact ⟨hLeft, by omega⟩

/-- In the existing s+2=j and m<j arm, the same diagnostic Q window
requires extra global room. Every guard is explicit and conditional. -/
theorem same_last_cut_q_window_room
    (P Q Z Y A : Nat → Nat) (K a m s j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m)
    (hRoom : s + 9 < K) (hAt : s + 2 = j) (hmj : m < j)
    (hQ0 : Q (s + 7) = 9) (hQ1 : Q (s + 8) = 0)
    (hQ2 : Q (s + 9) = 9) :
    m + j + 7 ≤ K ∧ 2 * m + 8 ≤ K := by
  have hOne : Q (s + 7 + 1) = 0 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using hQ1
  have hTwo : Q (s + 7 + 2) = 9 := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using hQ2
  have hLocation := four_edge_q_window_location P Q Z Y A K a m (s + 7)
    hR hFirst (by omega) hQ0 hOne hTwo
  have hRight := hLocation.2
  exact ⟨by omega, by omega⟩

/-- Uniform nonlocal constraints absent from a position-free necessary
entry relation. This predicate selects no new row or first-high witness. -/
def FirstHighReflectionConstraint (Q : Nat → Nat) (K m : Nat) : Prop :=
  (∀ i j, i < j → j < m → Q i % 2 = 1 → Q j = 9) ∧
  (∀ i j, j < i → i < K → K - 1 - m < j → Q i % 2 = 1 → Q j = 9) ∧
  (∀ i, i + 1 < K →
    (Q i % 2 = 1 → Q (i + 1) ≠ 9 → m ≤ i + 1) ∧
    (Q i ≠ 9 → Q (i + 1) % 2 = 1 → i + m + 1 ≤ K))

theorem first_high_reflection_constraint
    (P Q Z Y A : Nat → Nat) (K a m : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K a m) :
    FirstHighReflectionConstraint Q K m := by
  constructor
  · intro i j hij hjm hOdd
    exact first_high_odd_locks_suffix P Q Z Y A K a m i j
      hR hFirst (by omega) hOdd hij hjm
  · constructor
    · intro i j hji hi hRight hOdd
      exact first_high_reflected_odd_locks_prefix P Q Z Y A K a m i j
        hR hFirst hi (by omega) hji hRight hOdd
    · intro i hi
      exact first_high_turn_bounds P Q Z Y A K a m i hR hFirst hi

#print axioms first_high_odd_locks_suffix
#print axioms first_high_reflected_odd_locks_prefix
#print axioms first_high_turn_bounds
#print axioms four_edge_q_window_location
#print axioms same_last_cut_q_window_room
#print axioms FirstHighReflectionConstraint
#print axioms first_high_reflection_constraint

end Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
