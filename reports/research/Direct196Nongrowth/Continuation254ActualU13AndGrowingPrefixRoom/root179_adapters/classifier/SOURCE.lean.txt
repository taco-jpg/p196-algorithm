import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
This is a SAME-SPATIAL-index nongrowing predecessor classification.
The three output columns7,9,10 permit six profiles, not four: middle9 is
possible in the equal initial-cut states00 and11. No new caller restriction
removes these two silent-nine branches. All coefficient and carry arrays
belong to the same admissible finite row. No occurrence or exclusion claim.
The private balance helper is a literal source copy from source6a15.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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

theorem nongrowing_spatial_seven_nine_ten_predecessors
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hi : i+2 < L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L i = 7)
    (h1 : nextColumns q L (i+1) = 9)
    (h2 : nextColumns q L (i+2) = 10) :
    ([q i,q (i+1),q (i+2)] = [3,9,15] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,0,0,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,1,1,0]) ∨
    ([q i,q (i+1),q (i+2)] = [3,14,14] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,0,1,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,1,1,1]) ∨
    ([q i,q (i+1),q (i+2)] = [13,14,4] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,1,1,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,1,0,1]) ∨
    ([q i,q (i+1),q (i+2)] = [3,4,15] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,0,0,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,0,1,0]) ∨
    ([q i,q (i+1),q (i+2)] = [13,4,5] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,1,0,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,0,0,0]) ∨
    ([q i,q (i+1),q (i+2)] = [13,9,4] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,1,1,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,0,0,1]) := by
  have bQ0 := hq.2.2.1 i (by omega)
  have bQ1 := hq.2.2.1 (i+1) (by omega)
  have bQ2 := hq.2.2.1 (i+2) (by omega)
  have bL0 := carry_bounded q L hq.2.2.1 i (by omega)
  have bH0 := carry_bounded q L hq.2.2.1 (L-i) (Nat.sub_le L i)
  have bL1 := carry_bounded q L hq.2.2.1 (i+1) (by omega)
  have bH1 := carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have bL2 := carry_bounded q L hq.2.2.1 (i+2) (by omega)
  have bH2 := carry_bounded q L hq.2.2.1 (L-(i+2)) (Nat.sub_le L (i+2))
  have bL3 := carry_bounded q L hq.2.2.1 (i+3) (by omega)
  have bH3 := carry_bounded q L hq.2.2.1 (L-(i+3)) (Nat.sub_le L (i+3))
  obtain ⟨hLow1,hHigh0,hEmit0⟩ :=
    same_nongrowing_cell_balance q L i hq (by omega) hNG
  change carry q (i+1) = (q i + carry q i) / 10 at hLow1
  change carry q (L-i) = (q i + carry q (L-(i+1))) / 10 at hHigh0
  change nextColumns q L i + 10 * (carry q (i+1) + carry q (L-i)) =
    2 * q i + carry q i + carry q (L-(i+1)) at hEmit0
  rw [h0] at hEmit0
  obtain ⟨hLow2,hHigh1,hEmit1⟩ :=
    same_nongrowing_cell_balance q L (i+1) hq (by omega) hNG
  change carry q (i+2) = (q (i+1) + carry q (i+1)) / 10 at hLow2
  change carry q (L-(i+1)) = (q (i+1) + carry q (L-(i+2))) / 10 at hHigh1
  change nextColumns q L (i+1) + 10 * (carry q (i+2) + carry q (L-(i+1))) =
    2 * q (i+1) + carry q (i+1) + carry q (L-(i+2)) at hEmit1
  rw [h1] at hEmit1
  obtain ⟨hLow3,hHigh2,hEmit2⟩ :=
    same_nongrowing_cell_balance q L (i+2) hq (by omega) hNG
  change carry q (i+3) = (q (i+2) + carry q (i+2)) / 10 at hLow3
  change carry q (L-(i+2)) = (q (i+2) + carry q (L-(i+3))) / 10 at hHigh2
  change nextColumns q L (i+2) + 10 * (carry q (i+3) + carry q (L-(i+2))) =
    2 * q (i+2) + carry q (i+2) + carry q (L-(i+3)) at hEmit2
  rw [h2] at hEmit2
  have hLowCases : carry q i = 0 ∨ carry q i = 1 := by omega
  have hHighCases : carry q (L-i) = 0 ∨ carry q (L-i) = 1 := by omega
  rcases hLowCases with hA | hA
  · rcases hHighCases with hB | hB
    · by_cases hNine : q (i+1) = 9
      · have hState :
            q i = 3 ∧ q (i+1) = 9 ∧ q (i+2) = 15 ∧
            carry q (i+1) = 0 ∧ carry q (i+2) = 0 ∧ carry q (i+3) = 1 ∧
            carry q (L-(i+1)) = 1 ∧
            carry q (L-(i+2)) = 1 ∧ carry q (L-(i+3)) = 0 := by omega
        obtain ⟨hq0,hq1,hq2,hl1,hl2,hl3,hh1,hh2,hh3⟩ := hState
        apply Or.inl
        exact ⟨by simp only [hq0,hq1,hq2],
          by simp only [hA,hl1,hl2,hl3],
          by simp only [hB,hh1,hh2,hh3]⟩
      · have hState :
            q i = 3 ∧ q (i+1) = 14 ∧ q (i+2) = 14 ∧
            carry q (i+1) = 0 ∧ carry q (i+2) = 1 ∧ carry q (i+3) = 1 ∧
            carry q (L-(i+1)) = 1 ∧
            carry q (L-(i+2)) = 1 ∧ carry q (L-(i+3)) = 1 := by omega
        obtain ⟨hq0,hq1,hq2,hl1,hl2,hl3,hh1,hh2,hh3⟩ := hState
        apply Or.inr
        apply Or.inl
        exact ⟨by simp only [hq0,hq1,hq2],
          by simp only [hA,hl1,hl2,hl3],
          by simp only [hB,hh1,hh2,hh3]⟩
    · have hState :
          q i = 13 ∧ q (i+1) = 14 ∧ q (i+2) = 4 ∧
          carry q (i+1) = 1 ∧ carry q (i+2) = 1 ∧ carry q (i+3) = 0 ∧
          carry q (L-(i+1)) = 1 ∧
          carry q (L-(i+2)) = 0 ∧ carry q (L-(i+3)) = 1 := by omega
      obtain ⟨hq0,hq1,hq2,hl1,hl2,hl3,hh1,hh2,hh3⟩ := hState
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨by simp only [hq0,hq1,hq2],
        by simp only [hA,hl1,hl2,hl3],
        by simp only [hB,hh1,hh2,hh3]⟩
  · rcases hHighCases with hB | hB
    · have hState :
          q i = 3 ∧ q (i+1) = 4 ∧ q (i+2) = 15 ∧
          carry q (i+1) = 0 ∧ carry q (i+2) = 0 ∧ carry q (i+3) = 1 ∧
          carry q (L-(i+1)) = 0 ∧
          carry q (L-(i+2)) = 1 ∧ carry q (L-(i+3)) = 0 := by omega
      obtain ⟨hq0,hq1,hq2,hl1,hl2,hl3,hh1,hh2,hh3⟩ := hState
      apply Or.inr
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨by simp only [hq0,hq1,hq2],
        by simp only [hA,hl1,hl2,hl3],
        by simp only [hB,hh1,hh2,hh3]⟩
    · by_cases hNine : q (i+1) = 9
      · have hState :
            q i = 13 ∧ q (i+1) = 9 ∧ q (i+2) = 4 ∧
            carry q (i+1) = 1 ∧ carry q (i+2) = 1 ∧ carry q (i+3) = 0 ∧
            carry q (L-(i+1)) = 0 ∧
            carry q (L-(i+2)) = 0 ∧ carry q (L-(i+3)) = 1 := by omega
        obtain ⟨hq0,hq1,hq2,hl1,hl2,hl3,hh1,hh2,hh3⟩ := hState
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        exact ⟨by simp only [hq0,hq1,hq2],
          by simp only [hA,hl1,hl2,hl3],
          by simp only [hB,hh1,hh2,hh3]⟩
      · have hState :
            q i = 13 ∧ q (i+1) = 4 ∧ q (i+2) = 5 ∧
            carry q (i+1) = 1 ∧ carry q (i+2) = 0 ∧ carry q (i+3) = 0 ∧
            carry q (L-(i+1)) = 0 ∧
            carry q (L-(i+2)) = 0 ∧ carry q (L-(i+3)) = 0 := by omega
        obtain ⟨hq0,hq1,hq2,hl1,hl2,hl3,hh1,hh2,hh3⟩ := hState
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inr
        apply Or.inl
        exact ⟨by simp only [hq0,hq1,hq2],
          by simp only [hA,hl1,hl2,hl3],
          by simp only [hB,hh1,hh2,hh3]⟩

#print axioms nongrowing_spatial_seven_nine_ten_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming
