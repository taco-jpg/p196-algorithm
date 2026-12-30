import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore

/-!
Physical downstream restrictions at the earliest Y-high departure.
The current terminal-low column excludes a seven followed by at most six.
The Y14/E7 case therefore has a unique B/G/E successor with two correlated
Y/A allocations. This does not close the remaining original29 order arm.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourYHighDownstreamCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

set_option autoImplicit false
set_option Elab.async false

private theorem backward (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hIndex : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hIndex] using h

private theorem nongrowing (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hng : carry q L = 0)
    (hm : ∀ k, k < L → nextColumns q L k = r k) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi hq.2.2.2.1 hng
  rw [hm i hi] at h
  have hIndex : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hIndex] using h

private theorem growing (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ k, k < L + 1 → nextColumns q L k = r k)
    (hi0 : 0 < i) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi hq.2.2.2.1 hg
  rw [hm i (by omega)] at h
  have hIndex : L - (i - 1) = L - i + 1 := by omega
  simpa only [backCarry, hIndex] using h


/-- A physical seven at a triple-low cut cannot be followed by a
coefficient at most six. The final-low condition is used at the current
column; the obstruction is transported through the true reflected H bit. -/
theorem seven_low_exit_next_lower
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hCut : TripleLowCut q L i) (hSeven : q i = 7) :
    7 ≤ q (i + 1) := by
  by_cases hNext : 7 ≤ q (i + 1)
  · exact hNext
  · have hi : i < L := by omega
    have hSmall : q (i + 1) ≤ 6 := by omega
    have hF : Admissible L (row1 q L) := by
      simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
        NormalizationBridge.admissible_next q L hC.admissible
    have hH : Admissible L (row2 q L) := by
      simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
        NormalizationBridge.admissible_next (row1 q L) L hF
    have qbb1 := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
    have qbb2 := backCarry_bounded q L (i + 1 + 1) hC.admissible.2.2.1
    have fbb1 := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
    have fbb2 := backCarry_bounded (row1 q L) L (i + 1 + 1) hF.2.2.1
    have hbb0 := backCarry_bounded (row2 q L) L i hH.2.2.1
    have hbb1 := backCarry_bounded (row2 q L) L (i + 1) hH.2.2.1
    have hbb2 := backCarry_bounded (row2 q L) L (i + 1 + 1) hH.2.2.1
    have ql1 : carry q (i + 1) = 0 := by
      change (q i + carry q i) / 10 = 0
      rw [hSeven, hCut.1]
    have qr1 := backward q L (i + 1) hC.admissible hroom
    have qb1 : backCarry q L (i + 1) = 0 := by omega
    have qr0 := backward q L i hC.admissible hi
    rw [hSeven, qb1] at qr0
    have qb0 : backCarry q L i = 0 := by omega
    have qe0 := nongrowing q (row1 q L) L i hC.admissible
      hC.source_nongrowing (by intro k _hk; rfl) hi
    rw [hSeven, hCut.1, ql1, qb0, qb1] at qe0
    have f14 : row1 q L i = 14 := by omega
    have fl1 : carry (row1 q L) (i + 1) = 1 := by
      change (row1 q L i + carry (row1 q L) i) / 10 = 1
      rw [f14, hCut.2.1]
    have fr0 := backward (row1 q L) L i hF hi
    rw [f14] at fr0
    have fb0 : backCarry (row1 q L) L i = 1 := by omega
    have fe0 := nongrowing (row1 q L) (row2 q L) L i hF
      hC.first_nongrowing (by intro k _hk; rfl) hi
    rw [f14, hCut.2.1, fl1, fb0] at fe0
    have hBounds : 8 ≤ row2 q L i ∧ row2 q L i ≤ 9 := by omega
    have hl1 : carry (row2 q L) (i + 1) = 0 := by
      change (row2 q L i + carry (row2 q L) i) / 10 = 0
      rw [hCut.2.2, Nat.add_zero]
      omega
    have he0 := nongrowing (row2 q L) (row3 q L) L i hH
      hC.second_nongrowing (by intro k _hk; rfl) hi
    rw [hCut.2.2, hl1] at he0
    have hFinal := hC.whole_low i hi
    have hb0 : backCarry (row2 q L) L i = 1 := by omega
    have hr0 := backward (row2 q L) L i hH hi
    rw [hb0] at hr0
    have hb1 : backCarry (row2 q L) L (i + 1) = 1 := by omega
    have fb1 : backCarry (row1 q L) L (i + 1) = 1 := by omega
    have ql2 : carry q (i + 1 + 1) = 0 := by
      change (q (i + 1) + carry q (i + 1)) / 10 = 0
      rw [ql1, Nat.add_zero]
      omega
    have qe1 := nongrowing q (row1 q L) L (i + 1) hC.admissible
      hC.source_nongrowing (by intro k _hk; rfl) hroom
    rw [ql1, ql2, qb1] at qe1
    have fSmall : row1 q L (i + 1) ≤ 13 := by omega
    have fr1 := backward (row1 q L) L (i + 1) hF hroom
    rw [fb1] at fr1
    have fLower : 9 ≤ row1 q L (i + 1) := by omega
    have fl2 : carry (row1 q L) (i + 1 + 1) = 1 := by
      change (row1 q L (i + 1) + carry (row1 q L) (i + 1)) / 10 = 1
      rw [fl1]
      omega
    have fe1 := nongrowing (row1 q L) (row2 q L) L (i + 1) hF
      hC.first_nongrowing (by intro k _hk; rfl) hroom
    rw [fl1, fl2, fb1] at fe1
    have hSmallNext : row2 q L (i + 1) ≤ 8 := by omega
    have hr1 := backward (row2 q L) L (i + 1) hH hroom
    rw [hb1] at hr1
    omega

/-- The surviving Y14/E7 boundary has one next B/G/E row and two
correlated Y/A allocations. It does not assert an IncomingNineCut or
a renewed prefix invariant at the next column. -/
structure FourteenSevenNext
    (Y A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming_current : A i = 8
  source_current : B i = 18
  middle_current : G i = 16
  source_back_next : backCarry B U (i + 1) = 0
  y_low_next : carry Y (i + 1) = 1
  y_back_next : backCarry Y V (i + 1) = 0
  source_next : B (i + 1) = 9
  middle_next : G (i + 1) = 9
  output_next : E (i + 1) = 7
  source_low_after : carry B (i + 1 + 1) = 1
  source_back_after : backCarry B U (i + 1 + 1) = 0
  middle_low_after : carry G (i + 1 + 1) = 1
  middle_back_next : backCarry G U (i + 1) = 1
  middle_back_after : backCarry G U (i + 1 + 1) = 1
  y_low_after : carry Y (i + 1 + 1) = 0
  alternatives :
    (Y (i + 1) = 0 ∧ A (i + 1) = 1 ∧
      carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0 ∧
      backCarry Y V (i + 1 + 1) = 0) ∨
    (Y (i + 1) = 4 ∧ A (i + 1) = 10 ∧
      carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1 ∧
      backCarry Y V (i + 1 + 1) = 1)

/-- The actual Y map removes the B8 continuation, and the original
terminal bound removes E6. Both surviving incoming allocations remain. -/
theorem fourteen_seven_next
    (Y A B G E : Nat → Nat) (V U i : Nat)
    (hY : Admissible V Y) (hYng : carry Y V = 0)
    (hYA : ∀ k, k < V → nextColumns Y V k = A k)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V)
    (hYLow : carry Y i = 0) (hYBack : backCarry Y V i = 1)
    (hY14 : Y i = 14) (hE7 : E i = 7) :
    FourteenSevenNext Y A B G E V U i := by
  have hWidth := hC.width
  have hiV : i < V := by omega
  have hiU : i + 1 < U := by omega
  have hA := hC.incoming_admissible
  have hB := hC.outgoing.source_admissible
  have hG := hC.outgoing.middle_admissible
  have hAb1 := backCarry_bounded A V (i + 1) hA.2.2.1
  have hAb2 := backCarry_bounded A V (i + 1 + 1) hA.2.2.1
  have hBb1 := backCarry_bounded B U (i + 1) hB.2.2.1
  have hBb2 := backCarry_bounded B U (i + 1 + 1) hB.2.2.1
  have hGb1 := backCarry_bounded G U (i + 1) hG.2.2.1
  have hGb2 := backCarry_bounded G U (i + 1 + 1) hG.2.2.1
  have hYb1 := backCarry_bounded Y V (i + 1) hY.2.2.1
  have hYb2 := backCarry_bounded Y V (i + 1 + 1) hY.2.2.1
  have hEmit := hD.emitted_balance
  rw [hE7] at hEmit
  have hA8 : A i = 8 := by omega
  have hBb0 : backCarry B U (i + 1) = 0 := by omega
  have hB18 : B i = 18 := by
    have hs := hD.source_value
    omega
  have hG16 : G i = 16 := by
    have hg := hD.exit.middle_balance
    omega
  have hYl1 : carry Y (i + 1) = 1 := by
    change (Y i + carry Y i) / 10 = 1
    rw [hY14, hYLow]
  have hYe0 := nongrowing Y A V i hY hYng hYA hiV
  rw [hYl1, hYBack, hY14, hYLow, hA8] at hYe0
  have hYb0 : backCarry Y V (i + 1) = 0 := by omega
  have hYReverse := backward Y V (i + 1) hY hroom
  rw [hYb0] at hYReverse
  have hYSmall : Y (i + 1) ≤ 9 := by omega
  have hYForward :
      carry Y (i + 1 + 1) = (Y (i + 1) + 1) / 10 := by
    change (Y (i + 1) + carry Y (i + 1)) / 10 =
      (Y (i + 1) + 1) / 10
    rw [hYl1]
  have hYe1 := nongrowing Y A V (i + 1) hY hYng hYA hroom
  rw [hYl1, hYb0] at hYe1
  have hANonzero : A (i + 1) ≠ 0 := by
    intro hZero
    by_cases hNine : Y (i + 1) = 9
    · have hAfter : carry Y (i + 1 + 1) = 1 := by omega
      omega
    · have hAfter : carry Y (i + 1 + 1) = 0 := by omega
      omega
  have hAMap : ∀ k, k < V + 1 → nextColumns A V k = B k := by
    intro k hk
    exact hC.incoming_columns k (by omega)
  have hAe := growing A B V (i + 1) hA hC.incoming_growing
    hAMap (by omega) hroom
  simp only [Nat.add_sub_cancel] at hAe
  rw [hD.incoming_cut.back, hD.incoming_next_low, hA8] at hAe
  have hAForward :
      carry A (i + 1 + 1) = A (i + 1) / 10 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = A (i + 1) / 10
    rw [hD.incoming_next_low, Nat.add_zero]
  have hAReverse := backward A V (i + 1) hA hroom
  have hABound := hA.2.2.1 (i + 1) hroom
  have hALowBit := carry_bounded A V hA.2.2.1 (i + 1 + 1) (by omega)
  have hBReverse := backward B U (i + 1) hB hiU
  rw [hBb0] at hBReverse
  have hBSmall : B (i + 1) ≤ 9 := by omega
  have hACases :
      (A (i + 1) = 1 ∧ carry A (i + 1 + 1) = 0 ∧
        backCarry A V (i + 1) = 0) ∨
      (A (i + 1) = 10 ∧ carry A (i + 1 + 1) = 1 ∧
        backCarry A V (i + 1) = 1) := by
    by_cases hLow : carry A (i + 1 + 1) = 0
    · have hSmall : A (i + 1) ≤ 9 := by omega
      have hOne : A (i + 1) = 1 := by omega
      exact Or.inl ⟨hOne, hLow, by omega⟩
    · have hLow1 : carry A (i + 1 + 1) = 1 := by omega
      have hLarge : 10 ≤ A (i + 1) := by omega
      have hBack1 : backCarry A V (i + 1) = 1 := by omega
      exact Or.inr ⟨by omega, hLow1, hBack1⟩
  have hB9 : B (i + 1) = 9 := by
    rcases hACases with h1 | h10
    · rcases h1 with ⟨ha, hl, hb⟩
      omega
    · rcases h10 with ⟨ha, hl, hb⟩
      omega
  have hBb20 : backCarry B U (i + 1 + 1) = 0 := by omega
  have hBl2 : carry B (i + 1 + 1) = 1 := by
    change (B (i + 1) + carry B (i + 1)) / 10 = 1
    rw [hB9, hD.exit.source_next_low]
  have hBe := nongrowing B G U (i + 1) hB
    hC.outgoing.source_nongrowing hC.outgoing.source_columns hiU
  rw [hBl2, hBb0, hB9, hD.exit.source_next_low, hBb20] at hBe
  have hG9 : G (i + 1) = 9 := by omega
  have hGl2 : carry G (i + 1 + 1) = 1 := by
    change (G (i + 1) + carry G (i + 1)) / 10 = 1
    rw [hG9, hD.exit.middle_next_low]
  have hGe := growing G E U (i + 1) hG hC.outgoing.middle_growing
    hC.outgoing.middle_columns (by omega) hiU
  simp only [Nat.add_sub_cancel] at hGe
  rw [hGl2, hD.source_cut.middle_back, hG9, hG16,
    hD.exit.middle_next_low] at hGe
  have hELower := seven_low_exit_next_lower E (U + 1) i
    hC.final_low (by omega) hD.low_cut hE7
  have hE7Next : E (i + 1) = 7 := by omega
  have hGb11 : backCarry G U (i + 1) = 1 := by omega
  have hGReverse := backward G U (i + 1) hG hiU
  rw [hGb11, hG9] at hGReverse
  have hGb21 : backCarry G U (i + 1 + 1) = 1 := by omega
  have hYNotNine : Y (i + 1) ≠ 9 := by
    intro hNine
    have hAfter : carry Y (i + 1 + 1) = 1 := by omega
    have hInner : backCarry Y V (i + 1 + 1) = 0 := by omega
    have hA9 : A (i + 1) = 9 := by omega
    rcases hACases with h1 | h10
    · have hOne := h1.1
      omega
    · have hTen := h10.1
      omega
  have hYl2 : carry Y (i + 1 + 1) = 0 := by omega
  refine ⟨hA8, hB18, hG16, hBb0, hYl1, hYb0, hB9, hG9, hE7Next,
    hBl2, hBb20, hGl2, hGb11, hGb21, hYl2, ?_⟩
  rcases hACases with h1 | h10
  · rcases h1 with ⟨ha, hl, hb⟩
    exact Or.inl ⟨by omega, ha, hl, hb, by omega⟩
  · rcases h10 with ⟨ha, hl, hb⟩
    exact Or.inr ⟨by omega, ha, hl, hb, by omega⟩

/-- Exact surviving Y/A/E correlations at an earliest Y-high which
coincides with the old A departure. No r<j case is discarded. -/
def YHighDepartureCases
    (Y A B G E : Nat → Nat) (V U i : Nat) : Prop :=
  (Y i = 12 ∧ A i = 4 ∧ backCarry Y V (i + 1) = 0 ∧ E i = 0) ∨
  (Y i = 12 ∧ A i = 5 ∧ backCarry Y V (i + 1) = 1 ∧
    (E i = 1 ∨ E i = 2)) ∨
  (Y i = 13 ∧ A i = 6 ∧ backCarry Y V (i + 1) = 0 ∧
    (E i = 3 ∨ E i = 4)) ∨
  (Y i = 13 ∧ A i = 7 ∧ backCarry Y V (i + 1) = 1 ∧
    E i = 5 ∧ backCarry B U (i + 1) = 0) ∨
  (Y i = 14 ∧ A i = 8 ∧ backCarry Y V (i + 1) = 0 ∧
    ((E i = 7 ∧ FourteenSevenNext Y A B G E V U i) ∨ E i = 8))

theorem first_y_high_departure_downstream
    (Y A B G E : Nat → Nat) (V U i : Nat)
    (hY : Admissible V Y) (hYng : carry Y V = 0)
    (hYA : ∀ k, k < V → nextColumns Y V k = A k)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V)
    (hYLow : carry Y i = 0) (hYBack : backCarry Y V i = 1)
    (hLarge : 10 ≤ Y i) (hNotSix : E i ≠ 6) :
    YHighDepartureCases Y A B G E V U i := by
  have hi : i < V := by omega
  have hYBound := hY.2.2.1 i hi
  have hYBit := backCarry_bounded Y V (i + 1) hY.2.2.1
  have hBBit := backCarry_bounded B U (i + 1)
    hC.outgoing.source_admissible.2.2.1
  have hYLowNext : carry Y (i + 1) = 1 := by
    change (Y i + carry Y i) / 10 = 1
    rw [hYLow, Nat.add_zero]
    omega
  have hEq := nongrowing Y A V i hY hYng hYA hi
  rw [hYLowNext, hYBack, hYLow] at hEq
  have hLo := hD.incoming_lower
  have hHi := hD.incoming_upper
  have hEmit := hD.emitted_balance
  have hValues :
      (Y i = 12 ∧ A i = 4 ∧ backCarry Y V (i + 1) = 0) ∨
      (Y i = 12 ∧ A i = 5 ∧ backCarry Y V (i + 1) = 1) ∨
      (Y i = 13 ∧ A i = 6 ∧ backCarry Y V (i + 1) = 0) ∨
      (Y i = 13 ∧ A i = 7 ∧ backCarry Y V (i + 1) = 1) ∨
      (Y i = 14 ∧ A i = 8 ∧ backCarry Y V (i + 1) = 0) := by
    have hA : A i = 4 ∨ A i = 5 ∨ A i = 6 ∨ A i = 7 ∨ A i = 8 := by omega
    rcases hA with h4 | h5 | h6 | h7 | h8
    · exact Or.inl ⟨by omega, h4, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, h5, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h6, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h7, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h8, by omega⟩)))
  unfold YHighDepartureCases
  rcases hValues with h4 | h5 | h6 | h7 | h8
  · rcases h4 with ⟨hy, ha, hb⟩
    exact Or.inl ⟨hy, ha, hb, by omega⟩
  · rcases h5 with ⟨hy, ha, hb⟩
    exact Or.inr (Or.inl ⟨hy, ha, hb, by omega⟩)
  · rcases h6 with ⟨hy, ha, hb⟩
    exact Or.inr (Or.inr (Or.inl ⟨hy, ha, hb, by omega⟩))
  · rcases h7 with ⟨hy, ha, hb⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hy, ha, hb, by omega, by omega⟩)))
  · rcases h8 with ⟨hy, ha, hb⟩
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    refine ⟨hy, ha, hb, ?_⟩
    have hE : E i = 7 ∨ E i = 8 := by omega
    rcases hE with hSeven | hEight
    · exact Or.inl ⟨hSeven, fourteen_seven_next Y A B G E V U i
        hY hYng hYA hC hD hroom hYLow hYBack hy hSeven⟩
    · exact Or.inr hEight

#print axioms seven_low_exit_next_lower
#print axioms FourteenSevenNext
#print axioms FourteenSevenNext.mk
#print axioms fourteen_seven_next
#print axioms YHighDepartureCases
#print axioms first_y_high_departure_downstream

end Direct196Nongrowth.KFourUnitFourYHighDownstreamCore
