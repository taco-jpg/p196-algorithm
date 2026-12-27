import P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSixthEighteenIncoming

/-!
SOURCE_ONLY_NATIVE_PENDING.
This is the free-bit extension of the existing seven-cell argument.
The exact same incoming row and both full carry vectors are retained.
The six old five-cell arms extend to 1, 2, 0, 2, 0, 1 seven-cell outcomes.
Every outcome retains its original a/b pair. No occurrence or realization is asserted.
The private balance helper is copied literally from source9cecbcd9;
the two-cell balances reuse its A/B reasoning, with the C/E contradictions
and F extension proved from the same bounded physical equations.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile
open P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSixthEighteenIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def FreeBitEarlierSevenCellProfile (u : Nat → Nat) (U a b : Nat) : Prop :=
  (a = 0 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6] = [5, 2, 3, 12, 4, 9, 4] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5, carry u 6, carry u 7] = [0, 0, 0, 0, 1, 0, 0, 0] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3), carry u (U-4), carry u (U-5), carry u (U-6), carry u (U-7)] = [0, 0, 0, 1, 0, 0, 0, 1]) ∨
  (a = 0 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6] = [5, 2, 3, 12, 9, 8, 9] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5, carry u 6, carry u 7] = [0, 0, 0, 0, 1, 1, 0, 0] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3), carry u (U-4), carry u (U-5), carry u (U-6), carry u (U-7)] = [0, 0, 0, 1, 0, 0, 1, 1]) ∨
  (a = 0 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6] = [5, 2, 3, 12, 9, 8, 14] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5, carry u 6, carry u 7] = [0, 0, 0, 0, 1, 1, 0, 1] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3), carry u (U-4), carry u (U-5), carry u (U-6), carry u (U-7)] = [0, 0, 0, 1, 0, 0, 1, 1]) ∨
  (a = 1 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6] = [5, 6, 13, 11, 14, 8, 9] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5, carry u 6, carry u 7] = [0, 0, 0, 1, 1, 1, 0, 0] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3), carry u (U-4), carry u (U-5), carry u (U-6), carry u (U-7)] = [0, 0, 1, 1, 1, 0, 1, 1]) ∨
  (a = 1 ∧ b = 0 ∧
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6] = [5, 6, 13, 11, 14, 8, 14] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5, carry u 6, carry u 7] = [0, 0, 0, 1, 1, 1, 0, 1] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3), carry u (U-4), carry u (U-5), carry u (U-6), carry u (U-7)] = [0, 0, 1, 1, 1, 0, 1, 1]) ∨
  (a = 1 ∧ b = 1 ∧
    [u 0, u 1, u 2, u 3, u 4, u 5, u 6] = [5, 6, 18, 1, 14, 18, 14] ∧
    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5, carry u 6, carry u 7] = [0, 0, 0, 1, 0, 1, 1, 1] ∧
    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3), carry u (U-4), carry u (U-5), carry u (U-6), carry u (U-7)] = [0, 0, 1, 0, 1, 1, 1, 0])

private theorem same_nongrowing_cell_balance
    (u : Nat → Nat) (U i : Nat) (hu : Admissible U u)
    (hi : i < U) (hNG : carry u U = 0) :
    carry u (i+1) = (u i + carry u i) / 10 ∧
    carry u (U-i) = (u i + carry u (U-(i+1))) / 10 ∧
    nextColumns u U i + 10 * (carry u (i+1) + carry u (U-i)) =
      2 * u i + carry u i + carry u (U-(i+1)) := by
  have hIndex : U-1-i = U-(i+1) := by omega
  obtain ⟨hLow, hHigh⟩ :=
    folded_carry_transition u U i hi hu.2.2.2.1
  have hEmit := next_column_no_overflow u U i hi hu.2.2.2.1 hNG
  rw [hIndex] at hHigh hEmit
  exact ⟨hLow, hHigh, hEmit⟩

theorem free_bit_seventh_nine_six_predecessor_profiles
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hT : 7 ≤ T)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b)
    (h3 : t 3 = 4) (h4 : t 4 = 9) (h5 : t 5 = 18)
    (h6 : t 6 = 9) :
    (7 ≤ U ∧ U = T ∧ carry u U = 0 ∧
      NongrowingTenFourSevenProfile u U a b) ∧
    FreeBitEarlierSevenCellProfile u U a b := by
  have hOld := free_bit_sixth_eighteen_forces_nongrowing_predecessor
    u t U T a b hu hWidth hEdge ha hb hT h0 h1 h2 h3 h4 h5
  have hU : 7 ≤ U := hOld.1
  have hNG : carry u U = 0 := hOld.2.2.1
  have hProfile := hOld.2.2.2
  have b5 := hu.2.2.1 5 (by omega)
  have b6 := hu.2.2.1 6 (by omega)
  have bL6 := carry_bounded u U hu.2.2.1 6 (by omega)
  have bL7 := carry_bounded u U hu.2.2.1 7 (by omega)
  have bH6 := carry_bounded u U hu.2.2.1 (U-6) (Nat.sub_le U 6)
  have bH7 := carry_bounded u U hu.2.2.1 (U-7) (Nat.sub_le U 7)
  obtain ⟨hLow6, hHigh5, hEmit5⟩ :=
    same_nongrowing_cell_balance u U 5 hu (by omega) hNG
  obtain ⟨hLow7, hHigh6, hEmit6⟩ :=
    same_nongrowing_cell_balance u U 6 hu (by omega) hNG
  have hOut5 : nextColumns u U 5 = 18 := (hEdge 5 (by omega)).trans h5
  have hOut6 : nextColumns u U 6 = 9 := (hEdge 6 (by omega)).trans h6
  rw [hOut5] at hEmit5
  rw [hOut6] at hEmit6
  refine ⟨hOld, ?_⟩
  unfold NongrowingTenFourSevenProfile at hProfile
  unfold FreeBitEarlierSevenCellProfile
  rcases hProfile with hA | hB | hC | hD | hE | hF
  · obtain ⟨haCase, hbCase, hCoefficients, hLowPorts, hHighPorts⟩ := hA
    have hL5 : carry u 5 = 0 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hLowPorts
    have hH5 : carry u (U-5) = 0 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hHighPorts
    rw [hL5] at hLow6 hEmit5
    rw [hH5] at hHigh5 hEmit5
    have hCell5 : u 5 = 9 ∧ carry u 6 = 0 ∧ carry u (U-6) = 0 := by omega
    obtain ⟨hu5, hL6, hH6⟩ := hCell5
    rw [hL6] at hLow7 hEmit6
    rw [hH6] at hHigh6 hEmit6
    have hCell6 : u 6 = 4 ∧ carry u 7 = 0 ∧ carry u (U-7) = 1 := by omega
    obtain ⟨hu6, hL7, hH7⟩ := hCell6
    apply Or.inl
    refine ⟨haCase, hbCase, ?_, ?_, ?_⟩
    · simpa [hu5, hu6] using
        congrArg (fun xs : List Nat => xs ++ [u 5, u 6]) hCoefficients
    · simpa [hL6, hL7] using
        congrArg (fun xs : List Nat => xs ++ [carry u 6, carry u 7]) hLowPorts
    · simpa [hH6, hH7] using
        congrArg (fun xs : List Nat => xs ++ [carry u (U-6), carry u (U-7)]) hHighPorts
  · obtain ⟨haCase, hbCase, hCoefficients, hLowPorts, hHighPorts⟩ := hB
    have hL5 : carry u 5 = 1 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hLowPorts
    have hH5 : carry u (U-5) = 0 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hHighPorts
    rw [hL5] at hLow6 hEmit5
    rw [hH5] at hHigh5 hEmit5
    have hCell5 : u 5 = 8 ∧ carry u 6 = 0 ∧ carry u (U-6) = 1 := by omega
    obtain ⟨hu5, hL6, hH6⟩ := hCell5
    rw [hL6] at hLow7 hEmit6
    rw [hH6] at hHigh6 hEmit6
    have hCases : carry u 7 = 0 ∨ carry u 7 = 1 := by omega
    rcases hCases with hL7 | hL7
    · have hCell6 : u 6 = 9 ∧ carry u (U-7) = 1 := by omega
      obtain ⟨hu6, hH7⟩ := hCell6
      apply Or.inr
      apply Or.inl
      refine ⟨haCase, hbCase, ?_, ?_, ?_⟩
      · simpa [hu5, hu6] using
          congrArg (fun xs : List Nat => xs ++ [u 5, u 6]) hCoefficients
      · simpa [hL6, hL7] using
          congrArg (fun xs : List Nat => xs ++ [carry u 6, carry u 7]) hLowPorts
      · simpa [hH6, hH7] using
          congrArg (fun xs : List Nat => xs ++ [carry u (U-6), carry u (U-7)]) hHighPorts
    · have hCell6 : u 6 = 14 ∧ carry u (U-7) = 1 := by omega
      obtain ⟨hu6, hH7⟩ := hCell6
      apply Or.inr
      apply Or.inr
      apply Or.inl
      refine ⟨haCase, hbCase, ?_, ?_, ?_⟩
      · simpa [hu5, hu6] using
          congrArg (fun xs : List Nat => xs ++ [u 5, u 6]) hCoefficients
      · simpa [hL6, hL7] using
          congrArg (fun xs : List Nat => xs ++ [carry u 6, carry u 7]) hLowPorts
      · simpa [hH6, hH7] using
          congrArg (fun xs : List Nat => xs ++ [carry u (U-6), carry u (U-7)]) hHighPorts
  · obtain ⟨haCase, hbCase, hCoefficients, hLowPorts, hHighPorts⟩ := hC
    have hL5 : carry u 5 = 0 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hLowPorts
    have hH5 : carry u (U-5) = 1 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hHighPorts
    rw [hL5] at hLow6 hEmit5
    rw [hH5] at hHigh5 hEmit5
    exfalso
    omega
  · obtain ⟨haCase, hbCase, hCoefficients, hLowPorts, hHighPorts⟩ := hD
    have hL5 : carry u 5 = 1 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hLowPorts
    have hH5 : carry u (U-5) = 0 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hHighPorts
    rw [hL5] at hLow6 hEmit5
    rw [hH5] at hHigh5 hEmit5
    have hCell5 : u 5 = 8 ∧ carry u 6 = 0 ∧ carry u (U-6) = 1 := by omega
    obtain ⟨hu5, hL6, hH6⟩ := hCell5
    rw [hL6] at hLow7 hEmit6
    rw [hH6] at hHigh6 hEmit6
    have hCases : carry u 7 = 0 ∨ carry u 7 = 1 := by omega
    rcases hCases with hL7 | hL7
    · have hCell6 : u 6 = 9 ∧ carry u (U-7) = 1 := by omega
      obtain ⟨hu6, hH7⟩ := hCell6
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      refine ⟨haCase, hbCase, ?_, ?_, ?_⟩
      · simpa [hu5, hu6] using
          congrArg (fun xs : List Nat => xs ++ [u 5, u 6]) hCoefficients
      · simpa [hL6, hL7] using
          congrArg (fun xs : List Nat => xs ++ [carry u 6, carry u 7]) hLowPorts
      · simpa [hH6, hH7] using
          congrArg (fun xs : List Nat => xs ++ [carry u (U-6), carry u (U-7)]) hHighPorts
    · have hCell6 : u 6 = 14 ∧ carry u (U-7) = 1 := by omega
      obtain ⟨hu6, hH7⟩ := hCell6
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      refine ⟨haCase, hbCase, ?_, ?_, ?_⟩
      · simpa [hu5, hu6] using
          congrArg (fun xs : List Nat => xs ++ [u 5, u 6]) hCoefficients
      · simpa [hL6, hL7] using
          congrArg (fun xs : List Nat => xs ++ [carry u 6, carry u 7]) hLowPorts
      · simpa [hH6, hH7] using
          congrArg (fun xs : List Nat => xs ++ [carry u (U-6), carry u (U-7)]) hHighPorts
  · obtain ⟨haCase, hbCase, hCoefficients, hLowPorts, hHighPorts⟩ := hE
    have hL5 : carry u 5 = 0 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hLowPorts
    have hH5 : carry u (U-5) = 1 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hHighPorts
    rw [hL5] at hLow6 hEmit5
    rw [hH5] at hHigh5 hEmit5
    exfalso
    omega
  · obtain ⟨haCase, hbCase, hCoefficients, hLowPorts, hHighPorts⟩ := hF
    have hL5 : carry u 5 = 1 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hLowPorts
    have hH5 : carry u (U-5) = 1 := by
      simpa using congrArg (fun xs : List Nat => xs.getD 5 0) hHighPorts
    rw [hL5] at hLow6 hEmit5
    rw [hH5] at hHigh5 hEmit5
    have hCell5 : u 5 = 18 ∧ carry u 6 = 1 ∧ carry u (U-6) = 1 := by omega
    obtain ⟨hu5, hL6, hH6⟩ := hCell5
    rw [hL6] at hLow7 hEmit6
    rw [hH6] at hHigh6 hEmit6
    have hCell6 : u 6 = 14 ∧ carry u 7 = 1 ∧ carry u (U-7) = 0 := by omega
    obtain ⟨hu6, hL7, hH7⟩ := hCell6
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    refine ⟨haCase, hbCase, ?_, ?_, ?_⟩
    · simpa [hu5, hu6] using
        congrArg (fun xs : List Nat => xs ++ [u 5, u 6]) hCoefficients
    · simpa [hL6, hL7] using
        congrArg (fun xs : List Nat => xs ++ [carry u 6, carry u 7]) hLowPorts
    · simpa [hH6, hH7] using
        congrArg (fun xs : List Nat => xs ++ [carry u (U-6), carry u (U-7)]) hHighPorts

#print axioms free_bit_seventh_nine_six_predecessor_profiles

end P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming
