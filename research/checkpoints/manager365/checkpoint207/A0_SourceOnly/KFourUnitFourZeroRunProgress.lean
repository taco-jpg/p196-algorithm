import P196.Direct196Nongrowth.KFourUnitFourSecondBoundaryPauseCore

/-!
Applications of the existing Foundation zero-interval laws to the SAME
post-departure rows. No Foundation law is reproved. The two stable modes
of an arbitrary zero interval are retained; the mixed entry is transient.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroRunProgress

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryPauseCore

set_option autoImplicit false
set_option Elab.async false

/-- The existing arbitrary-length Foundation interval theorem, with its
two modes transported through the supplied nongrowing digit join. -/
theorem nongrowing_zero_run_modes
    (B G : Nat → Nat) (U a n : Nat)
    (hB : Admissible U B) (hNG : carry B U = 0)
    (hMap : ∀ i, i < U → nextColumns B U i = G i)
    (hn : 2 ≤ n) (hRoom : a + n ≤ U)
    (hZero : ∀ i, a ≤ i → i < a + n → G i = 0) :
    (∀ i, a ≤ i → i < a + n → B i = 0) ∨
    (∀ i, a ≤ i → i < a + n → B i = 9) := by
  apply simultaneous_zero_interval B U a n hB hn hRoom
  intro i hia hin
  apply next_zero_no_overflow B U i hNG
  rw [hMap i (by omega)]
  exact hZero i hia hin

/-- At the actual 01 source cut a zero image has source coefficient10.
The successor cut is10, and nongrowth derives strict successor room. -/
theorem mixed_zero_entry
    (B G : Nat → Nat) (U a : Nat)
    (hB : Admissible U B) (hNG : carry B U = 0)
    (hMap : ∀ i, i < U → nextColumns B U i = G i)
    (ha : a < U) (hLow : carry B a = 0)
    (hBack : backCarry B U a = 1) (hZero : G a = 0) :
    B a = 10 ∧ carry B (a + 1) = 1 ∧
      backCarry B U (a + 1) = 0 ∧ a + 1 < U := by
  have hz : nextColumns B U a = 0 := by rw [hMap a ha, hZero]
  have hd := next_zero_no_overflow B U a hNG hz
  have hc := simultaneous_zero_carries B U a hB ha hd.1 hd.2
  have hLowDigit := hd.1
  have hNextCarry := hc.1
  have hInnerCarry := hc.2
  have he := column_equation B a
  have hValue : B a = 10 := by omega
  have hNext : carry B (a + 1) = 1 := by omega
  have hInner : backCarry B U (a + 1) = 0 := by omega
  have hStrict : a + 1 < U := by
    by_cases hEq : a + 1 = U
    · rw [hEq, hNG] at hNext
      omega
    · omega
  exact ⟨hValue, hNext, hInner, hStrict⟩

/-- The transient zero cannot belong to an interval of two zero columns.
The statement quantifies over every length rather than choosing a bound. -/
theorem mixed_zero_run_length
    (B G : Nat → Nat) (U a n : Nat)
    (hB : Admissible U B) (hNG : carry B U = 0)
    (hMap : ∀ i, i < U → nextColumns B U i = G i)
    (ha : a < U) (hLow : carry B a = 0)
    (hBack : backCarry B U a = 1) (hRoom : a + n ≤ U)
    (hZero : ∀ i, a ≤ i → i < a + n → G i = 0) :
    n ≤ 1 := by
  by_cases hn : n ≤ 1
  · exact hn
  have hFirst : G a = 0 := hZero a (by omega) (by omega)
  have hEntry := mixed_zero_entry B G U a hB hNG hMap ha hLow hBack hFirst
  have hTen := hEntry.1
  have hModes := nongrowing_zero_run_modes B G U a n hB hNG hMap
    (by omega) hRoom hZero
  rcases hModes with h0 | h9
  · have h := h0 a (by omega) (by omega)
    omega
  · have h := h9 a (by omega) (by omega)
    omega

/-- The same transient zero is followed by a nonzero middle coefficient
and a positive emitted coefficient. All index room is derived. -/
theorem mixed_zero_positive_next
    (B G E : Nat → Nat) (U a : Nat)
    (hC : SameEdges B G E U) (ha : a < U)
    (hLow : carry B a = 0) (hBack : backCarry B U a = 1)
    (hZero : G a = 0) :
    B a = 10 ∧ carry B (a + 1) = 1 ∧
      backCarry B U (a + 1) = 0 ∧ a + 1 < U ∧
      G (a + 1) ≠ 0 ∧ 0 < E (a + 1) := by
  have hEntry := mixed_zero_entry B G U a hC.source_admissible
    hC.source_nongrowing hC.source_columns ha hLow hBack hZero
  have hNext : G (a + 1) ≠ 0 := by
    intro hz
    have hBound := mixed_zero_run_length B G U a 2
      hC.source_admissible hC.source_nongrowing hC.source_columns
      ha hLow hBack (by omega) (by
        intro i hia hin
        by_cases hEq : i = a
        · simpa only [hEq] using hZero
        · have hEq : i = a + 1 := by omega
          simpa only [hEq] using hz)
    omega
  have hPositive : 0 < E (a + 1) := by
    by_contra hNot
    have hEZero : E (a + 1) = 0 := by omega
    have hActual : nextColumns G U (a + 1) = 0 := by
      rw [hC.middle_columns (a + 1) (by omega), hEZero]
    have hd := next_zero_overflow G U (a + 1) hC.middle_admissible.1
      hC.middle_growing (by omega) hActual
    have hHigh : backOutput G U a = 0 := by
      simpa only [Nat.add_sub_cancel] using hd.2.2.2
    have hGLow : carry G (a + 1) = 0 := by
      have hBit := carry_bounded G U hC.middle_admissible.2.2.1 a (by omega)
      change (G a + carry G a) / 10 = 0
      rw [hZero]
      omega
    have hBackEquation := back_column_equation G U a
      hC.middle_admissible.2.2.2.1 ha
    have hBackBit := backCarry_bounded G U (a + 1)
      hC.middle_admissible.2.2.1
    have hGBack : backCarry G U (a + 1) = 0 := by omega
    have hNextBack := back_column_equation G U (a + 1)
      hC.middle_admissible.2.2.2.1 hEntry.2.2.2
    have hOutputBound : backOutput G U (a + 1) ≤ 9 :=
      output_bounded G _
    have hSmall : G (a + 1) ≤ 9 := by omega
    have hColumn := column_equation G (a + 1)
    have hGZero : G (a + 1) = 0 := by
      have hLowDigit := hd.2.2.1
      omega
    exact hNext hGZero
  exact ⟨hEntry.1, hEntry.2.1, hEntry.2.2.1,
    hEntry.2.2.2, hNext, hPositive⟩

/-- If a zero interval of length at least two starts after the single
positive bridge, its stable source-nine mode is impossible. Its source
is identically zero; the bridge carries are00 and its image is odd.
This does not assert existence or a later return to this state. -/
theorem next_stable_zero_source
    (B G : Nat → Nat) (U a n : Nat)
    (hB : Admissible U B) (hNG : carry B U = 0)
    (hMap : ∀ i, i < U → nextColumns B U i = G i)
    (ha : a < U) (hLow : carry B a = 0)
    (hBack : backCarry B U a = 1) (hZero : G a = 0)
    (hn : 2 ≤ n) (hRoom : a + 2 + n ≤ U)
    (hBand : ∀ i, a + 2 ≤ i → i < a + 2 + n → G i = 0) :
    (∀ i, a + 2 ≤ i → i < a + 2 + n → B i = 0) ∧
      carry B (a + 2) = 0 ∧ backCarry B U (a + 2) = 0 ∧
      B (a + 1) ≤ 8 ∧ G (a + 1) = 2 * B (a + 1) + 1 := by
  have hEntry := mixed_zero_entry B G U a hB hNG hMap ha hLow hBack hZero
  have hNextLow := hEntry.2.1
  have hNextBack := hEntry.2.2.1
  have hz : nextColumns B U (a + 2) = 0 := by
    rw [hMap (a + 2) (by omega)]
    exact hBand (a + 2) (by omega) (by omega)
  have hd := next_zero_no_overflow B U (a + 2) hNG hz
  have hLowDigit := hd.1
  have hHighDigit := hd.2
  have hModes := nongrowing_zero_run_modes B G U (a + 2) n hB hNG hMap
    hn hRoom hBand
  have hStable : ∀ i, a + 2 ≤ i → i < a + 2 + n → B i = 0 := by
    rcases hModes with h0 | h9
    · exact h0
    · have hb9 := h9 (a + 2) (by omega) (by omega)
      have he := column_equation B (a + 2)
      have hb := back_column_equation B U (a + 2) hB.2.2.2.1 (by omega)
      have hl := carry_bounded B U hB.2.2.1 (a + 2) (by omega)
      have hbi := backCarry_bounded B U (a + 3) hB.2.2.1
      have hl1 : carry B (a + 2) = 1 := by omega
      have hb1 : backCarry B U (a + 2) = 1 := by
        have hbb := backCarry_bounded B U (a + 2) hB.2.2.1
        have hInner : backCarry B U (a + 2 + 1) ≤ 1 :=
          backCarry_bounded B U (a + 2 + 1) hB.2.2.1
        omega
      have hPrevLow := column_equation B (a + 1)
      have hPrevBack := back_column_equation B U (a + 1) hB.2.2.2.1 (by omega)
      have hPrevDigit := output_bounded B (a + 1)
      have hPrevHigh : backOutput B U (a + 1) ≤ 9 := output_bounded B _
      simp only [Nat.add_assoc] at hPrevLow hPrevBack
      omega
  have hb0 := hStable (a + 2) (by omega) (by omega)
  have hc := zero_column_carries B U (a + 2) hB (by omega) hb0 hd.1 hd.2
  have hStableLow := hc.1
  have hStableBack := hc.2.2.1
  have hPrevLow := column_equation B (a + 1)
  have hPrevDigit := output_bounded B (a + 1)
  have hPrevBack := back_column_equation B U (a + 1) hB.2.2.2.1 (by omega)
  have hEmission := next_column_no_overflow B U (a + 1) (by omega)
    hB.2.2.2.1 hNG
  rw [hMap (a + 1) (by omega)] at hEmission
  have hIndex : U - 1 - (a + 1) = U - (a + 2) := by omega
  change G (a + 1) + 10 * (carry B (a + 1 + 1) + backCarry B U (a + 1)) =
    2 * B (a + 1) + carry B (a + 1) + carry B (U - 1 - (a + 1)) at hEmission
  rw [hIndex] at hEmission
  change G (a + 1) + 10 * (carry B (a + 1 + 1) + backCarry B U (a + 1)) =
    2 * B (a + 1) + carry B (a + 1) + backCarry B U (a + 2) at hEmission
  simp only [Nat.add_assoc] at hPrevLow hPrevBack hEmission
  exact ⟨hStable, hc.1, hc.2.2.1, by omega, by omega⟩

/-- A universal law on the supplied rows. Its cut conditions are
conclusion implications, not added original-frame caller premises. -/
def ZeroRunLaw (B G E : Nat → Nat) (U : Nat) : Prop :=
  ∀ a, a < U → carry B a = 0 → backCarry B U a = 1 → G a = 0 →
    (B a = 10 ∧ carry B (a + 1) = 1 ∧
      backCarry B U (a + 1) = 0 ∧ a + 1 < U ∧
      G (a + 1) ≠ 0 ∧ 0 < E (a + 1)) ∧
    (∀ n, a + n ≤ U →
      (∀ i, a ≤ i → i < a + n → G i = 0) → n ≤ 1) ∧
    (∀ n, 2 ≤ n → a + 2 + n ≤ U →
      (∀ i, a + 2 ≤ i → i < a + 2 + n → G i = 0) →
      (∀ i, a + 2 ≤ i → i < a + 2 + n → B i = 0) ∧
        carry B (a + 2) = 0 ∧ backCarry B U (a + 2) = 0 ∧
        B (a + 1) ≤ 8 ∧ G (a + 1) = 2 * B (a + 1) + 1)

theorem same_edges_zero_run_law
    (B G E : Nat → Nat) (U : Nat) (hC : SameEdges B G E U) :
    ZeroRunLaw B G E U := by
  intro a ha hl hb hz
  refine ⟨mixed_zero_positive_next B G E U a hC ha hl hb hz, ?_, ?_⟩
  · intro n hRoom hBand
    exact mixed_zero_run_length B G U a n hC.source_admissible
      hC.source_nongrowing hC.source_columns ha hl hb hRoom hBand
  · intro n hn hRoom hBand
    exact next_stable_zero_source B G U a n hC.source_admissible
      hC.source_nongrowing hC.source_columns ha hl hb hz hn hRoom hBand

structure LargeEightZeroRunProgress
    (Q Z Y A B G E : Nat → Nat) (K U i : Nat) : Prop where
  old_small : LargeEightZeroSmallPorts Q Z Y A B G E K U i
  transient : B (i + 5) = 9 → G (i + 6) = 0 →
    B (i + 6) = 10 ∧ carry B (i + 7) = 1 ∧
      backCarry B U (i + 7) = 0 ∧ i + 7 < U ∧
      G (i + 7) ≠ 0 ∧ 0 < E (i + 7)
  length_bound : B (i + 5) = 9 → G (i + 6) = 0 →
    ∀ n, i + 6 + n ≤ U →
      (∀ a, i + 6 ≤ a → a < i + 6 + n → G a = 0) → n ≤ 1
  stable_successor : B (i + 5) = 9 → G (i + 6) = 0 →
    ∀ n, 2 ≤ n → i + 8 + n ≤ U →
      (∀ a, i + 8 ≤ a → a < i + 8 + n → G a = 0) →
      (∀ a, i + 8 ≤ a → a < i + 8 + n → B a = 0) ∧
        carry B (i + 8) = 0 ∧ backCarry B U (i + 8) = 0 ∧
        B (i + 7) ≤ 8 ∧ G (i + 7) = 2 * B (i + 7) + 1

/-- SAME old record first; the B10/E1 arm and both incoming A orientations
are retained. The new bounds apply only to the old B9/G0 subcase. -/
theorem large_eight_zero_run_progress
    (Q Z Y A B G E : Nat → Nat) (K U i : Nat)
    (hC : CoupledRows A B G E (K + 1) U) (hi : i + 5 < K)
    (hOld : LargeEightZeroSmallPorts Q Z Y A B G E K U i) :
    LargeEightZeroRunProgress Q Z Y A B G E K U i := by
  have hWidth := hC.width
  have hAfter := hOld.old_unit.old_terminal.old_successor.old_final.old_pause.after_columns
  have hLowPrevious : carry B (i + 5) = 0 := by
    simpa only [Nat.add_assoc] using hAfter.source_low_after
  have hBackPrevious : backCarry B U (i + 5) = 1 :=
    hOld.old_unit.old_terminal.old_successor.source_back_next
  have hCut : B (i + 5) = 9 →
      carry B (i + 6) = 0 ∧ backCarry B U (i + 6) = 1 := by
    intro hNine
    have hLow : carry B (i + 6) = 0 := by
      have h : carry B (i + 5 + 1) = 0 := by
        change (B (i + 5) + carry B (i + 5)) / 10 = 0
        simp only [hNine, hLowPrevious, Nat.reduceAdd, Nat.reduceDiv]
      simpa only [Nat.add_assoc] using h
    have hb := back_column_equation B U (i + 5)
      hC.outgoing.source_admissible.2.2.2.1 (by omega)
    have hBit := backCarry_bounded B U (i + 6)
      hC.outgoing.source_admissible.2.2.1
    simp only [Nat.add_assoc] at hb
    exact ⟨hLow, by omega⟩
  refine ⟨hOld, ?_, ?_, ?_⟩
  · intro hNine hZero
    have hc := hCut hNine
    have h := mixed_zero_positive_next B G E U (i + 6)
      hC.outgoing (by omega) hc.1 hc.2 hZero
    simpa only [Nat.add_assoc] using h
  · intro hNine _hZero n hRoom hBand
    have hc := hCut hNine
    exact mixed_zero_run_length B G U (i + 6) n
      hC.outgoing.source_admissible hC.outgoing.source_nongrowing
      hC.outgoing.source_columns (by omega) hc.1 hc.2 hRoom hBand
  · intro hNine hZero n hn hRoom hBand
    have hc := hCut hNine
    have h := next_stable_zero_source B G U (i + 6) n
      hC.outgoing.source_admissible hC.outgoing.source_nongrowing
      hC.outgoing.source_columns (by omega) hc.1 hc.2 hZero hn
      (by simpa only [Nat.add_assoc] using hRoom)
      (by simpa only [Nat.add_assoc] using hBand)
    simpa only [Nat.add_assoc] using h

#print axioms nongrowing_zero_run_modes
#print axioms mixed_zero_entry
#print axioms mixed_zero_run_length
#print axioms mixed_zero_positive_next
#print axioms next_stable_zero_source
#print axioms ZeroRunLaw
#print axioms same_edges_zero_run_law
#print axioms LargeEightZeroRunProgress
#print axioms large_eight_zero_run_progress

end Direct196Nongrowth.KFourUnitFourZeroRunProgress
