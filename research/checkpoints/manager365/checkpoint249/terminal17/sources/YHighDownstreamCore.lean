import P196.Direct196Nongrowth.KFourUnitFourCoupledExitCore
import P196.Direct196Nongrowth.KFourGrowingNineHighObstruction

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

/-- The true first successor of two emitted sevens. The reflected bits
are part of this cut; no renewed TripleLowCut is asserted. -/
def SevenStartCut (q : Nat → Nat) (L i : Nat) : Prop :=
  carry q i = 0 ∧ carry (row1 q L) i = 1 ∧
    carry (row2 q L) i = 0 ∧ backCarry q L i = 0 ∧
    backCarry (row1 q L) L i = 1 ∧ backCarry (row2 q L) L i = 1

/-- The stable forward carry phase on a continued seven band. -/
def SevenStableCut (q : Nat → Nat) (L i : Nat) : Prop :=
  carry q i = 0 ∧ carry (row1 q L) i = 1 ∧
    carry (row2 q L) i = 1

private theorem seven_rows (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) :
    Admissible L (row1 q L) ∧ Admissible L (row2 q L) := by
  have hF : Admissible L (row1 q L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next q L hC.admissible
  have hH : Admissible L (row2 q L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L hF
  exact ⟨hF, hH⟩

theorem seven_pair_start
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hCut : TripleLowCut q L i)
    (hSeven : q i = 7) (hNext : q (i + 1) = 7) :
    SevenStartCut q L (i + 1) ∧
      row1 q L i = 14 ∧ row2 q L i = 9 ∧ row3 q L i = 9 ∧
      ¬ TripleLowCut q L (i + 1) := by
  have hi : i < L := by omega
  obtain ⟨hF, hH⟩ := seven_rows q L hC
  have qa := backCarry_bounded q L (i + 1 + 1) hC.admissible.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i + 1 + 1) hF.2.2.1
  have ha := backCarry_bounded (row2 q L) L (i + 1) hH.2.2.1
  have hb := backCarry_bounded (row2 q L) L i hH.2.2.1
  have ql : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hSeven, hCut.1]
  have ql2 : carry q (i + 1 + 1) = 0 := by
    change (q (i + 1) + carry q (i + 1)) / 10 = 0
    rw [hNext, ql]
  have qr1 := backward q L (i + 1) hC.admissible hroom
  rw [hNext] at qr1
  have qb1 : backCarry q L (i + 1) = 0 := by omega
  have qr0 := backward q L i hC.admissible hi
  rw [hSeven, qb1] at qr0
  have qb0 : backCarry q L i = 0 := by omega
  have qe0 := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro n _hn; rfl) hi
  rw [hSeven, hCut.1, ql, qb0, qb1] at qe0
  have f14 : row1 q L i = 14 := by omega
  have qe1 := nongrowing q (row1 q L) L (i + 1) hC.admissible
    hC.source_nongrowing (by intro n _hn; rfl) hroom
  rw [hNext, ql, ql2, qb1] at qe1
  have fNext : 14 ≤ row1 q L (i + 1) ∧ row1 q L (i + 1) ≤ 15 := by omega
  have fr1 := backward (row1 q L) L (i + 1) hF hroom
  have fb1 : backCarry (row1 q L) L (i + 1) = 1 := by omega
  have fr0 := backward (row1 q L) L i hF hi
  rw [f14, fb1] at fr0
  have fb0 : backCarry (row1 q L) L i = 1 := by omega
  have fl1 : carry (row1 q L) (i + 1) = 1 := by
    change (row1 q L i + carry (row1 q L) i) / 10 = 1
    rw [f14, hCut.2.1]
  have fe0 := nongrowing (row1 q L) (row2 q L) L i hF
    hC.first_nongrowing (by intro n _hn; rfl) hi
  rw [f14, hCut.2.1, fl1, fb0, fb1] at fe0
  have h9 : row2 q L i = 9 := by omega
  have hl1 : carry (row2 q L) (i + 1) = 0 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = 0
    rw [h9, hCut.2.2]
  have he0 := nongrowing (row2 q L) (row3 q L) L i hH
    hC.second_nongrowing (by intro n _hn; rfl) hi
  rw [h9, hCut.2.2, hl1] at he0
  have hFinal := hC.whole_low i hi
  have hb0 : backCarry (row2 q L) L i = 1 := by omega
  have hr0 := backward (row2 q L) L i hH hi
  rw [h9, hb0] at hr0
  have hb1 : backCarry (row2 q L) L (i + 1) = 1 := by omega
  have d9 : row3 q L i = 9 := by omega
  refine ⟨⟨ql, fl1, hl1, qb1, fb1, hb1⟩, f14, h9, d9, ?_⟩
  intro hRenewed
  have hFalse := hRenewed.2.1
  omega

/-- The actual row equations retained throughout a seven band. -/
def SevenStableCell (q : Nat → Nat) (L i : Nat) : Prop :=
  SevenStableCut q L i ∧
    row1 q L i = 14 + backCarry q L (i + 1) ∧
    row2 q L i = 9 + 2 * backCarry q L (i + 1) +
      backCarry (row1 q L) L (i + 1) ∧
    row3 q L i + 10 * (1 + backCarry (row2 q L) L i) =
      2 * row2 q L i + 1 + backCarry (row2 q L) L (i + 1) ∧
    row3 q L i ≤ 9

private theorem seven_middle_ports
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hQ : carry q i = 0) (hFwd : carry (row1 q L) i = 1)
    (hSeven : q i = 7) :
    carry q (i + 1) = 0 ∧ carry (row1 q L) (i + 1) = 1 ∧
    row1 q L i = 14 + backCarry q L (i + 1) ∧
    row2 q L i = 9 + 2 * backCarry q L (i + 1) +
      backCarry (row1 q L) L (i + 1) := by
  have hF := (seven_rows q L hC).1
  have qa := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
  have ql : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hSeven, hQ]
  have qr := backward q L i hC.admissible hi
  rw [hSeven] at qr
  have qb : backCarry q L i = 0 := by omega
  have qe := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro n _hn; rfl) hi
  rw [hSeven, hQ, ql, qb] at qe
  have fv : row1 q L i = 14 + backCarry q L (i + 1) := by omega
  have fl : carry (row1 q L) (i + 1) = 1 := by
    change (row1 q L i + carry (row1 q L) i) / 10 = 1
    rw [hFwd, fv]
    omega
  have fr := backward (row1 q L) L i hF hi
  rw [fv] at fr
  have fb : backCarry (row1 q L) L i = 1 := by omega
  have fe := nongrowing (row1 q L) (row2 q L) L i hF
    hC.first_nongrowing (by intro n _hn; rfl) hi
  rw [hFwd, fl, fb, fv] at fe
  exact ⟨ql, fl, fv, by omega⟩

private theorem seven_start_to_stable
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hs : SevenStartCut q L i)
    (hSeven : q i = 7) (hNext : q (i + 1) = 7) :
    SevenStableCut q L (i + 1) := by
  have hi : i < L := by omega
  obtain ⟨ql, fl, _fv, hv⟩ :=
    seven_middle_ports q L i hC hi hs.1 hs.2.1 hSeven
  have hF := (seven_rows q L hC).1
  have qa := backCarry_bounded q L (i + 1 + 1) hC.admissible.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i + 1 + 1) hF.2.2.1
  have qr := backward q L (i + 1) hC.admissible hroom
  rw [hNext] at qr
  have qb : backCarry q L (i + 1) = 0 := by omega
  have hn := seven_middle_ports q L (i + 1) hC hroom ql fl hNext
  have fn := hn.2.2.1
  have fr := backward (row1 q L) L (i + 1) hF hroom
  have fb : backCarry (row1 q L) L (i + 1) = 1 := by omega
  have h10 : row2 q L i = 10 := by omega
  have hl : carry (row2 q L) (i + 1) = 1 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = 1
    rw [h10, hs.2.2.1]
  exact ⟨ql, fl, hl⟩

private theorem seven_stable_step
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hs : SevenStableCut q L i) (hSeven : q i = 7) :
    SevenStableCut q L (i + 1) ∧ SevenStableCell q L i := by
  obtain ⟨hF, hH⟩ := seven_rows q L hC
  obtain ⟨ql, fl, fv, hv⟩ :=
    seven_middle_ports q L i hC hi hs.1 hs.2.1 hSeven
  have qa := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
  have hRange : 9 ≤ row2 q L i ∧ row2 q L i ≤ 12 := by omega
  have hl : carry (row2 q L) (i + 1) = 1 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = 1
    rw [hs.2.2]
    omega
  have he := nongrowing (row2 q L) (row3 q L) L i hH
    hC.second_nongrowing (by intro n _hn; rfl) hi
  rw [hs.2.2, hl] at he
  exact ⟨⟨ql, fl, hl⟩, hs, fv, hv, he, hC.whole_low i hi⟩

private theorem seven_stable_walk
    (q : Nat → Nat) (L a n : Nat)
    (hC : LowWordContext q L) (hs : SevenStableCut q L a)
    (hroom : a + n ≤ L) (hband : ∀ i, a ≤ i → i < a + n → q i = 7) :
    SevenStableCut q L (a + n) ∧
      (∀ i, a ≤ i → i < a + n → SevenStableCell q L i) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro i hi hi'; omega
  | succ n ih =>
      intro hroom hband
      obtain ⟨hc, hp⟩ := ih (by omega)
        (by intro i hi hi'; exact hband i hi (by omega))
      obtain ⟨hn, hv⟩ := seven_stable_step q L (a + n) hC
        (by omega) hc (hband (a + n) (by omega) (by omega))
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hn
      · intro i hi hi'
        by_cases hlt : i < a + n
        · exact hp i hi hlt
        · have heq : i = a + n := by omega
          simpa only [heq] using hv

/-- The full terminal-low equation excludes the four coefficients
congruent to one modulo five at this actual forward carry phase. -/
theorem seven_stable_forbidden
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hs : SevenStableCut q L i) :
    q i ≠ 1 ∧ q i ≠ 6 ∧ q i ≠ 11 ∧ q i ≠ 16 := by
  have hExclude : ¬ (q i = 1 ∨ q i = 6 ∨ q i = 11 ∨ q i = 16) := by
    intro hBad
    obtain ⟨hF, hH⟩ := seven_rows q L hC
    have qa := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
    have fa := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
    have ha := backCarry_bounded (row2 q L) L (i + 1) hH.2.2.1
    have ql : carry q (i + 1) = q i / 10 := by
      change (q i + carry q i) / 10 = q i / 10
      rw [hs.1, Nat.add_zero]
    have qr := backward q L i hC.admissible hi
    have qe := nongrowing q (row1 q L) L i hC.admissible
      hC.source_nongrowing (by intro n _hn; rfl) hi
    rw [hs.1] at qe
    have fCases :
        (2 ≤ row1 q L i ∧ row1 q L i ≤ 3) ∨
        (12 ≤ row1 q L i ∧ row1 q L i ≤ 13) := by
      rcases hBad with h1 | h6 | h11 | h16
      · rw [h1] at ql qr qe
        exact Or.inl (by omega)
      · rw [h6] at ql qr qe
        exact Or.inr (by omega)
      · rw [h11] at ql qr qe
        exact Or.inl (by omega)
      · rw [h16] at ql qr qe
        exact Or.inr (by omega)
    have fl : carry (row1 q L) (i + 1) = (row1 q L i + 1) / 10 := by
      change (row1 q L i + carry (row1 q L) i) / 10 =
        (row1 q L i + 1) / 10
      rw [hs.2.1]
    have fr := backward (row1 q L) L i hF hi
    have fe := nongrowing (row1 q L) (row2 q L) L i hF
      hC.first_nongrowing (by intro n _hn; rfl) hi
    rw [hs.2.1] at fe
    have hRange : 5 ≤ row2 q L i ∧ row2 q L i ≤ 8 := by
      rcases fCases with hf | hf <;> omega
    have hl : carry (row2 q L) (i + 1) = 0 := by
      change (row2 q L i + carry (row2 q L) i) / 10 = 0
      rw [hs.2.2]
      omega
    have hr := backward (row2 q L) L i hH hi
    have hb : backCarry (row2 q L) L i = 0 := by omega
    have he := nongrowing (row2 q L) (row3 q L) L i hH
      hC.second_nongrowing (by intro n _hn; rfl) hi
    rw [hs.2.2, hl, hb] at he
    have hFinal := hC.whole_low i hi
    omega
  exact ⟨fun h => hExclude (Or.inl h),
    fun h => hExclude (Or.inr (Or.inl h)),
    fun h => hExclude (Or.inr (Or.inr (Or.inl h))),
    fun h => hExclude (Or.inr (Or.inr (Or.inr h)))⟩

/-- A zero escape from the stable phase restores all three low carries
at the next cut. This is an actual return usable by the existing
zero-band contract, without assuming a post-departure zero interval. -/
theorem seven_stable_zero_reset
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hs : SevenStableCut q L i) (hZero : q i = 0) :
    TripleLowCut q L (i + 1) := by
  have hF := (seven_rows q L hC).1
  have qa := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
  have ql : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hZero, hs.1]
  have qr := backward q L i hC.admissible hi
  rw [hZero, Nat.zero_add] at qr
  have qb : backCarry q L i = 0 := by omega
  have qe := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro n _hn; rfl) hi
  rw [hZero, hs.1, ql, qb] at qe
  have fSmall : row1 q L i ≤ 1 := by omega
  have fl : carry (row1 q L) (i + 1) = 0 := by
    change (row1 q L i + carry (row1 q L) i) / 10 = 0
    rw [hs.2.1]
    omega
  have fr := backward (row1 q L) L i hF hi
  have fb : backCarry (row1 q L) L i = 0 := by omega
  have fe := nongrowing (row1 q L) (row2 q L) L i hF
    hC.first_nongrowing (by intro n _hn; rfl) hi
  rw [hs.2.1, fl, fb] at fe
  have hSmall : row2 q L i ≤ 4 := by omega
  have hl : carry (row2 q L) (i + 1) = 0 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = 0
    rw [hs.2.2]
    omega
  exact ⟨ql, fl, hl⟩

/-- The exceptional immediate escape retains all six actual carry ports. -/
def SevenEarlyEscape (q : Nat → Nat) (L i : Nat) : Prop :=
  (q i = 2 ∨ q i = 3 ∨ q i = 4) ∧
    carry q i = 0 ∧ carry (row1 q L) i = 1 ∧
    carry (row2 q L) i = 0 ∧ backCarry q L i = 0 ∧
    backCarry (row1 q L) L i = 0 ∧ backCarry (row2 q L) L i = 1

theorem seven_start_successor
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hs : SevenStartCut q L i) (hSeven : q i = 7) :
    SevenEarlyEscape q L (i + 1) ∨ SevenStableCut q L (i + 1) := by
  have hi : i < L := by omega
  obtain ⟨hF, hH⟩ := seven_rows q L hC
  obtain ⟨ql, fl, _fv, hv⟩ :=
    seven_middle_ports q L i hC hi hs.1 hs.2.1 hSeven
  have qa1 := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have qa2 := backCarry_bounded q L (i + 1 + 1) hC.admissible.2.2.1
  have fa1 := backCarry_bounded (row1 q L) L (i + 1) hF.2.2.1
  have fa2 := backCarry_bounded (row1 q L) L (i + 1 + 1) hF.2.2.1
  have ha1 := backCarry_bounded (row2 q L) L (i + 1) hH.2.2.1
  have ha2 := backCarry_bounded (row2 q L) L (i + 1 + 1) hH.2.2.1
  have hlb := carry_bounded (row2 q L) L hH.2.2.1 (i + 1) (by omega)
  by_cases hHigh : carry (row2 q L) (i + 1) = 1
  · exact Or.inr ⟨ql, fl, hHigh⟩
  · have hl : carry (row2 q L) (i + 1) = 0 := by omega
    have hForward : (row2 q L i + 0) / 10 = 0 := by
      change (row2 q L i + carry (row2 q L) i) / 10 = 0 at hl
      simpa only [hs.2.2.1] using hl
    have h9 : row2 q L i = 9 := by omega
    have qb1 : backCarry q L (i + 1) = 0 := by omega
    have fb1 : backCarry (row1 q L) L (i + 1) = 0 := by omega
    have hr0 := backward (row2 q L) L i hH hi
    rw [h9, hs.2.2.2.2.2] at hr0
    have hb1 : backCarry (row2 q L) L (i + 1) = 1 := by omega
    have qr1 := backward q L (i + 1) hC.admissible hroom
    rw [qb1] at qr1
    have qSmall : q (i + 1) ≤ 9 := by omega
    have ql2 : carry q (i + 1 + 1) = 0 := by
      change (q (i + 1) + carry q (i + 1)) / 10 = 0
      rw [ql, Nat.add_zero]
      omega
    have qe1 := nongrowing q (row1 q L) L (i + 1) hC.admissible
      hC.source_nongrowing (by intro n _hn; rfl) hroom
    rw [ql, ql2, qb1] at qe1
    have fr1 := backward (row1 q L) L (i + 1) hF hroom
    rw [fb1] at fr1
    have fSmall : row1 q L (i + 1) ≤ 9 := by omega
    have fl2 : carry (row1 q L) (i + 1 + 1) =
        (row1 q L (i + 1) + 1) / 10 := by
      change (row1 q L (i + 1) + carry (row1 q L) (i + 1)) / 10 =
        (row1 q L (i + 1) + 1) / 10
      rw [fl]
    have fe1 := nongrowing (row1 q L) (row2 q L) L (i + 1) hF
      hC.first_nongrowing (by intro n _hn; rfl) hroom
    rw [fl, fb1] at fe1
    have hr1 := backward (row2 q L) L (i + 1) hH hroom
    rw [hb1] at hr1
    have hLower : 9 ≤ row2 q L (i + 1) := by omega
    have hUpper := hH.2.2.1 (i + 1) hroom
    have hl2 : carry (row2 q L) (i + 1 + 1) =
        row2 q L (i + 1) / 10 := by
      change (row2 q L (i + 1) + carry (row2 q L) (i + 1)) / 10 =
        row2 q L (i + 1) / 10
      rw [hl, Nat.add_zero]
    have he1 := nongrowing (row2 q L) (row3 q L) L (i + 1) hH
      hC.second_nongrowing (by intro n _hn; rfl) hroom
    rw [hl, hb1] at he1
    have hFinal := hC.whole_low (i + 1) hroom
    have hFourteen : row2 q L (i + 1) ≤ 14 := by omega
    have hValues : q (i + 1) = 2 ∨ q (i + 1) = 3 ∨ q (i + 1) = 4 := by
      by_cases hNine : row1 q L (i + 1) = 9
      · exact Or.inr (Or.inr (by omega))
      · have fEight : row1 q L (i + 1) ≤ 8 := by omega
        have fAfter : carry (row1 q L) (i + 1 + 1) = 0 := by omega
        have fRange : 4 ≤ row1 q L (i + 1) ∧ row1 q L (i + 1) ≤ 6 := by omega
        by_cases hTwo : q (i + 1) = 2
        · exact Or.inl hTwo
        · exact Or.inr (Or.inl (by omega))
    exact Or.inl ⟨hValues, ql, fl, hl, qb1, fb1, hb1⟩

private theorem first_not_seven (q : Nat → Nat) (a n : Nat)
    (hstop : q (a + n) ≠ 7) :
    ∃ r, a ≤ r ∧ r ≤ a + n ∧ q r ≠ 7 ∧
      (∀ i, a ≤ i → i < r → q i = 7) := by
  induction n generalizing a with
  | zero =>
      refine ⟨a, by omega, by omega, ?_, ?_⟩
      · simpa only [Nat.add_zero] using hstop
      · intro i hi hi'; omega
  | succ n ih =>
      by_cases hfirst : q a = 7
      · have hlast : q (a + 1 + n) ≠ 7 := by
          have heq : a + 1 + n = a + (n + 1) := by omega
          simpa only [heq] using hstop
        obtain ⟨r, hr0, hr1, hne, hprior⟩ := ih (a + 1) hlast
        refine ⟨r, by omega, by omega, hne, ?_⟩
        intro i hi hi'
        by_cases heq : i = a
        · simpa only [heq] using hfirst
        · exact hprior i (by omega) hi'
      · exact ⟨a, by omega, by omega, hfirst, by intro i hi hi'; omega⟩

/-- An arbitrary seven band reaches a genuine first escape no later
than the SAME supplied high endpoint. The endpoint bound is on row3,
not on q. A small immediate escape and the stable carry phase are both
retained; a zero in the stable phase gives a real low-carry return. -/
def SevenRunToHigh (q : Nat → Nat) (L j k : Nat) : Prop :=
  SevenStartCut q L (j + 1) ∧ ¬ TripleLowCut q L (j + 1) ∧
    row1 q L j = 14 ∧ row2 q L j = 9 ∧ row3 q L j = 9 ∧
    ∃ r, j + 2 ≤ r ∧ r ≤ k ∧ 2 * r < L ∧ q r ≠ 7 ∧
      (∀ i, j + 1 ≤ i → i < r → q i = 7) ∧
      (∀ i, j + 2 ≤ i → i < r → SevenStableCell q L i) ∧
      ((r = j + 2 ∧ SevenEarlyEscape q L r) ∨ SevenStableCut q L r) ∧
      (q r ≠ 1 ∧ q r ≠ 6 ∧ q r ≠ 11 ∧ q r ≠ 16) ∧
      row3 q L r ≤ 9 ∧
      (q r = 0 → r < k ∧ TripleLowCut q L (r + 1)) ∧
      (r = k → q r = 10 ∨ q r = 12 ∨ q r = 13 ∨ q r = 14 ∨
        q r = 15 ∨ q r = 17 ∨ q r = 18)

theorem seven_run_to_high
    (q : Nat → Nat) (L j k : Nat)
    (hC : LowWordContext q L) (hCut : TripleLowCut q L j)
    (hSeven : q j = 7) (hNext : q (j + 1) = 7)
    (hjk : j + 1 ≤ k) (hk : 2 * k < L) (hHigh : 10 ≤ q k) :
    SevenRunToHigh q L j k := by
  have hStart := seven_pair_start q L j hC (by omega) hCut hSeven hNext
  have hLast : j + 1 + (k - (j + 1)) = k := by omega
  obtain ⟨r, hr0, hr1, hne, hband⟩ := first_not_seven q (j + 1)
    (k - (j + 1)) (by rw [hLast]; omega)
  have hrk : r ≤ k := by omega
  have hr : j + 2 ≤ r := by
    by_cases heq : r = j + 1
    · have hSevenAt : q r = 7 := by simpa only [heq] using hNext
      exact False.elim (hne hSevenAt)
    · omega
  have hrL : r < L := by omega
  have hOutcome :
      ((r = j + 2 ∧ SevenEarlyEscape q L r) ∨ SevenStableCut q L r) ∧
      (∀ i, j + 2 ≤ i → i < r → SevenStableCell q L i) := by
    by_cases heq : r = j + 2
    · have hAfter := seven_start_successor q L (j + 1) hC (by omega)
        hStart.1 hNext
      have hIndex : j + 1 + 1 = r := by omega
      rw [hIndex] at hAfter
      refine ⟨?_, ?_⟩
      · rcases hAfter with hSmall | hStable
        · exact Or.inl ⟨heq, hSmall⟩
        · exact Or.inr hStable
      · intro i hi hi'; omega
    · have hSecond : q (j + 1 + 1) = 7 :=
        hband (j + 1 + 1) (by omega) (by omega)
      have hStable := seven_start_to_stable q L (j + 1) hC
        (by omega) hStart.1 hNext hSecond
      have hIndex : j + 1 + 1 = j + 2 := by omega
      rw [hIndex] at hStable
      have hEnd : j + 2 + (r - (j + 2)) = r := by omega
      obtain ⟨hc, hw⟩ := seven_stable_walk q L (j + 2) (r - (j + 2))
        hC hStable (by omega)
        (by intro i hi hi'; exact hband i (by omega) (by omega))
      rw [hEnd] at hc hw
      exact ⟨Or.inr hc, hw⟩
  have hExcluded : q r ≠ 1 ∧ q r ≠ 6 ∧ q r ≠ 11 ∧ q r ≠ 16 := by
    rcases hOutcome.1 with hEarly | hStable
    · rcases hEarly.2.1 with h2 | h3 | h4 <;> omega
    · exact seven_stable_forbidden q L r hC hrL hStable
  have hReset : q r = 0 → r < k ∧ TripleLowCut q L (r + 1) := by
    intro hz
    have hBefore : r < k := by
      by_cases heq : r = k
      · rw [← heq] at hHigh
        omega
      · omega
    refine ⟨hBefore, ?_⟩
    rcases hOutcome.1 with hEarly | hStable
    · rcases hEarly.2.1 with h2 | h3 | h4 <;> omega
    · exact seven_stable_zero_reset q L r hC hrL hStable hz
  have hTerminal : r = k → q r = 10 ∨ q r = 12 ∨ q r = 13 ∨
      q r = 14 ∨ q r = 15 ∨ q r = 17 ∨ q r = 18 := by
    intro heq
    have hUpper := hC.admissible.2.2.1 r hrL
    have hLower : 10 ≤ q r := by simpa only [heq] using hHigh
    omega
  exact ⟨hStart.1, hStart.2.2.2.2, hStart.2.1, hStart.2.2.1,
    hStart.2.2.2.1, r, hr, hrk, by omega, hne, hband, hOutcome.2,
    hOutcome.1, hExcluded, hC.whole_low r hrL, hReset, hTerminal⟩

#print axioms SevenStartCut
#print axioms SevenStableCut
#print axioms seven_pair_start
#print axioms SevenStableCell
#print axioms seven_stable_forbidden
#print axioms seven_stable_zero_reset
#print axioms SevenEarlyEscape
#print axioms seven_start_successor
#print axioms SevenRunToHigh
#print axioms seven_run_to_high
private theorem escape_quotient_bounds (n c : Nat) (hc : c = n / 10) :
    10 * c ≤ n ∧ n ≤ 10 * c + 9 := by
  have hm := Nat.mod_lt n (by decide : 0 < 10)
  have he := Nat.mod_add_div n 10
  rw [← hc] at he
  omega


private theorem growing_eighteen_predecessors
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi2 : 2 ≤ i) (hiU : i < U)
    (hBefore : E (i - 1) = 7) (hEighteen : E i = 18) :
    G (i - 2) = 17 ∧ G (i - 1) = 9 ∧
      carry G (i - 1) = 1 ∧ backCarry G U (i - 1) = 0 ∧
      G i = 8 ∧ carry G i = 1 ∧ backCarry G U i = 0 ∧
      carry G (i + 1) = 0 := by
  have hp : 0 < i - 1 := by omega
  have hpU : i - 1 < U := by omega
  have hp2U : i - 2 < U := by omega
  have hIndex1 : i - 1 + 1 = i := by omega
  have hIndex2 : i - 1 - 1 = i - 2 := by omega
  have hIndex3 : i - 2 + 1 = i - 1 := by omega
  have glp := carry_bounded G U hG.2.2.1 (i - 1) (by omega)
  have gl := carry_bounded G U hG.2.2.1 i (by omega)
  have gln := carry_bounded G U hG.2.2.1 (i + 1) (by omega)
  have gbp := backCarry_bounded G U (i - 1) hG.2.2.1
  have gb := backCarry_bounded G U i hG.2.2.1
  have gbn := backCarry_bounded G U (i + 1) hG.2.2.1
  have gLp : carry G i = (G (i - 1) + carry G (i - 1)) / 10 := by
    simpa only [hIndex1] using
      (show carry G (i - 1 + 1) =
        (G (i - 1) + carry G (i - 1)) / 10 from rfl)
  have gL : carry G (i + 1) = (G i + carry G i) / 10 := rfl
  have gRp := backward G U (i - 1) hG hpU
  rw [hIndex1] at gRp
  have gR := backward G U i hG hiU
  have gRpp := backward G U (i - 2) hG hp2U
  rw [hIndex3] at gRpp
  have gLpBounds := escape_quotient_bounds
    (G (i - 1) + carry G (i - 1)) (carry G i) gLp
  have gLBounds := escape_quotient_bounds
    (G i + carry G i) (carry G (i + 1)) gL
  have gRpBounds := escape_quotient_bounds
    (G (i - 1) + backCarry G U i) (backCarry G U (i - 1)) gRp
  have gRppBounds := escape_quotient_bounds
    (G (i - 2) + backCarry G U (i - 1)) (backCarry G U (i - 2)) gRpp
  have gePrev := growing G E U (i - 1) hG hGrow
    hMap hp hpU
  rw [hIndex1, hIndex2, hBefore] at gePrev
  have hPreviousDigit :
      G (i - 1) + carry G (i - 1) ≤ 10 * carry G i + 7 := by omega
  have ge := growing G E U i hG hGrow
    hMap (by omega) hiU
  rw [hEighteen] at ge
  have hCurrentDigit : G i + carry G i = 10 * carry G (i + 1) + 9 := by omega
  have hReflectedDigit :
      G (i - 1) + backCarry G U i = 10 * backCarry G U (i - 1) + 9 := by omega
  have hgBackPrev : backCarry G U (i - 1) = 0 := by omega
  have hgLow : carry G i = 1 := by omega
  have hgPrev : G (i - 1) = 9 := by omega
  have hgPrevLow : carry G (i - 1) = 1 := by omega
  have hgBack : backCarry G U i = 0 := by omega
  have hgCurrent : G i = 8 := by omega
  have hgAfter : carry G (i + 1) = 0 := by omega
  have glpp := carry_bounded G U hG.2.2.1 (i - 2) (by omega)
  have gbpp := backCarry_bounded G U (i - 2) hG.2.2.1
  have gLpp : carry G (i - 1) =
      (G (i - 2) + carry G (i - 2)) / 10 := by
    simpa only [hIndex3] using
      (show carry G (i - 2 + 1) =
        (G (i - 2) + carry G (i - 2)) / 10 from rfl)
  have gLppBounds := escape_quotient_bounds
    (G (i - 2) + carry G (i - 2)) (carry G (i - 1)) gLpp
  have hgPrevPrev : G (i - 2) = 17 := by omega
  exact ⟨hgPrevPrev, hgPrev, hgPrevLow, hgBackPrev, hgCurrent, hgLow, hgBack, hgAfter⟩

private theorem growing_left_digit_bound
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi0 : 0 < i) (hi : i < U) :
    G i + carry G i ≤ 10 * carry G (i + 1) + E i := by
  have hIndex : i - 1 + 1 = i := by omega
  have hb := backward G U (i - 1) hG (by omega)
  rw [hIndex] at hb
  have hLower := (escape_quotient_bounds
    (G (i - 1) + backCarry G U i) (backCarry G U (i - 1)) hb).1
  have he := growing G E U i hG hGrow hMap hi0 hi
  omega

/-- An actual growing edge cannot emit three sevens followed by eighteen.
The proof uses the true forward and reflected carries of the same G.
It does not assume independent bits or a fixed word width. -/
theorem growing_seven_triple_not_eighteen
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi4 : 4 ≤ i) (hi : i < U)
    (hOne : E (i - 1) = 7) (hTwo : E (i - 2) = 7)
    (hThree : E (i - 3) = 7) : E i ≠ 18 := by
  intro h18
  have hPrior := growing_eighteen_predecessors G E U i hG hGrow hMap
    (by omega) hi hOne h18
  have h17 := hPrior.1
  have hLowAfter := hPrior.2.2.1
  have hIndex1 : i - 2 + 1 = i - 1 := by omega
  have hIndex2 : i - 2 - 1 = i - 3 := by omega
  have hIndex3 : i - 3 + 1 = i - 2 := by omega
  have ha := backCarry_bounded G U (i - 1) hG.2.2.1
  have hLowBit := carry_bounded G U hG.2.2.1 (i - 2) (by omega)
  have hBackBit := backCarry_bounded G U (i - 3) hG.2.2.1
  have hr17 := backward G U (i - 2) hG (by omega)
  rw [hIndex1, h17] at hr17
  have hBack17 : backCarry G U (i - 2) = 1 := by omega
  have he := growing G E U (i - 2) hG hGrow hMap (by omega) (by omega)
  rw [hIndex1, hIndex2, hTwo, h17, hLowAfter, hBack17] at he
  have hBackPrevious : backCarry G U (i - 3) = 1 := by omega
  have hr := backward G U (i - 3) hG (by omega)
  rw [hIndex3, hBack17, hBackPrevious] at hr
  have hNine : G (i - 3) = 9 := by omega
  have hLowZero : carry G (i - 2) = 0 := by omega
  have hBound := growing_left_digit_bound G E U (i - 3) hG hGrow hMap
    (by omega) (by omega)
  rw [hIndex3, hThree, hNine, hLowZero] at hBound
  omega

def SevenRunWithoutEighteen (q : Nat → Nat) (L j k : Nat) : Prop :=
  SevenStartCut q L (j + 1) ∧ ¬ TripleLowCut q L (j + 1) ∧
    row1 q L j = 14 ∧ row2 q L j = 9 ∧ row3 q L j = 9 ∧
    ∃ r, j + 2 ≤ r ∧ r ≤ k ∧ 2 * r < L ∧ q r ≠ 7 ∧ q r ≠ 18 ∧
      (∀ i, j + 1 ≤ i → i < r → q i = 7) ∧
      (∀ i, j + 2 ≤ i → i < r → SevenStableCell q L i) ∧
      ((r = j + 2 ∧ SevenEarlyEscape q L r) ∨ SevenStableCut q L r) ∧
      (q r ≠ 1 ∧ q r ≠ 6 ∧ q r ≠ 11 ∧ q r ≠ 16) ∧
      row3 q L r ≤ 9 ∧
      (q r = 0 → r < k ∧ TripleLowCut q L (r + 1)) ∧
      (r = k → q r = 10 ∨ q r = 12 ∨ q r = 13 ∨ q r = 14 ∨
        q r = 15 ∨ q r = 17)

/-- The same arbitrary seven continuation has no eighteen as its first
escape. The short boundary uses the retained G_j=16; all later positions
use the three-seven obstruction on the true growing edge. -/
theorem seven_run_without_eighteen
    (A B G E : Nat → Nat) (V U j k : Nat)
    (hC : CoupledRows A B G E V U) (hj : 3 ≤ j)
    (hStart : E j = 7) (hGStart : G j = 16)
    (hRun : SevenRunToHigh E (U + 1) j k) :
    SevenRunWithoutEighteen E (U + 1) j k := by
  rcases hRun with ⟨hs, hNotLow, hf, hh, hd, r, hr, hrk, hHalf, hne,
    hband, hCells, hPhase, hExcluded, hFinal, hZeroReturn, hTerminal⟩
  have hrU : r < U := by omega
  have hOne : E (r - 1) = 7 := hband (r - 1) (by omega) (by omega)
  have hNotEighteen : E r ≠ 18 := by
    intro h18
    by_cases hShort : r = j + 2
    · have hPorts := growing_eighteen_predecessors G E U r
        hC.outgoing.middle_admissible hC.outgoing.middle_growing
        hC.outgoing.middle_columns (by omega) hrU hOne h18
      have hIndex : r - 2 = j := by omega
      have h17 : G j = 17 := by simpa only [hIndex] using hPorts.1
      omega
    · have hLong : j + 3 ≤ r := by omega
      have hTwo : E (r - 2) = 7 := hband (r - 2) (by omega) (by omega)
      have hThree : E (r - 3) = 7 := by
        by_cases hAtStart : r - 3 = j
        · simpa only [hAtStart] using hStart
        · exact hband (r - 3) (by omega) (by omega)
      exact growing_seven_triple_not_eighteen G E U r
        hC.outgoing.middle_admissible hC.outgoing.middle_growing
        hC.outgoing.middle_columns (by omega) hrU hOne hTwo hThree h18
  have hTerminalNew : r = k →
      E r = 10 ∨ E r = 12 ∨ E r = 13 ∨ E r = 14 ∨ E r = 15 ∨ E r = 17 := by
    intro heq
    have hOld := hTerminal heq
    omega
  exact ⟨hs, hNotLow, hf, hh, hd, r, hr, hrk, hHalf, hne, hNotEighteen,
    hband, hCells, hPhase, hExcluded, hFinal, hZeroReturn, hTerminalNew⟩

#print axioms growing_seven_triple_not_eighteen
#print axioms SevenRunWithoutEighteen
#print axioms seven_run_without_eighteen


/-- The true source cut forced by a seventeen after three sevens. -/
private theorem growing_seventeen_predecessors
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi4 : 4 ≤ i) (hiU : i < U)
    (hOne : E (i - 1) = 7) (hTwo : E (i - 2) = 7)
    (hThree : E (i - 3) = 7) (hSeventeen : E i = 17) :
    G (i - 2) = 0 ∧ G (i - 1) = 7 ∧ G i = 9 ∧
      carry G (i - 1) = 0 ∧ backCarry G U (i - 1) = 0 ∧
      carry G i = 0 ∧ backCarry G U i = 1 ∧
      carry G (i + 1) = 0 ∧ backCarry G U (i + 1) = 1 := by
  have hIndex1 : i - 1 + 1 = i := by omega
  have hIndex2 : i - 1 - 1 = i - 2 := by omega
  have hIndex3 : i - 2 + 1 = i - 1 := by omega
  have hIndex4 : i - 2 - 1 = i - 3 := by omega
  have hIndex5 : i - 3 + 1 = i - 2 := by omega
  have glpp := carry_bounded G U hG.2.2.1 (i - 2) (by omega)
  have glp := carry_bounded G U hG.2.2.1 (i - 1) (by omega)
  have gl := carry_bounded G U hG.2.2.1 i (by omega)
  have gln := carry_bounded G U hG.2.2.1 (i + 1) (by omega)
  have gbppp := backCarry_bounded G U (i - 3) hG.2.2.1
  have gbpp := backCarry_bounded G U (i - 2) hG.2.2.1
  have gbp := backCarry_bounded G U (i - 1) hG.2.2.1
  have gb := backCarry_bounded G U i hG.2.2.1
  have gbn := backCarry_bounded G U (i + 1) hG.2.2.1
  have gv := hG.2.2.1 i hiU
  have gLp : carry G i =
      (G (i - 1) + carry G (i - 1)) / 10 := by
    simpa only [hIndex1] using
      (show carry G (i - 1 + 1) =
        (G (i - 1) + carry G (i - 1)) / 10 from rfl)
  have gLpp : carry G (i - 1) =
      (G (i - 2) + carry G (i - 2)) / 10 := by
    simpa only [hIndex3] using
      (show carry G (i - 2 + 1) =
        (G (i - 2) + carry G (i - 2)) / 10 from rfl)
  have gL : carry G (i + 1) = (G i + carry G i) / 10 := rfl
  have gRp := backward G U (i - 1) hG (by omega)
  rw [hIndex1] at gRp
  have gR := backward G U i hG hiU
  have gRppp := backward G U (i - 3) hG (by omega)
  rw [hIndex5] at gRppp
  have gLpBounds := escape_quotient_bounds
    (G (i - 1) + carry G (i - 1)) (carry G i) gLp
  have gLppBounds := escape_quotient_bounds
    (G (i - 2) + carry G (i - 2)) (carry G (i - 1)) gLpp
  have gLBounds := escape_quotient_bounds
    (G i + carry G i) (carry G (i + 1)) gL
  have gRpBounds := escape_quotient_bounds
    (G (i - 1) + backCarry G U i) (backCarry G U (i - 1)) gRp
  have gRBounds := escape_quotient_bounds
    (G i + backCarry G U (i + 1)) (backCarry G U i) gR
  have gRpppBounds := escape_quotient_bounds
    (G (i - 3) + backCarry G U (i - 2))
    (backCarry G U (i - 3)) gRppp
  have ge := growing G E U i hG hGrow hMap (by omega) hiU
  rw [hSeventeen] at ge
  have gePrev := growing G E U (i - 1) hG hGrow hMap
    (by omega) (by omega)
  rw [hIndex1, hIndex2, hOne] at gePrev
  have gePrevPrev := growing G E U (i - 2) hG hGrow hMap
    (by omega) (by omega)
  rw [hIndex3, hIndex4, hTwo] at gePrevPrev
  have hBoundOne := growing_left_digit_bound G E U (i - 1)
    hG hGrow hMap (by omega) (by omega)
  rw [hIndex1, hOne] at hBoundOne
  have hBoundTwo := growing_left_digit_bound G E U (i - 2)
    hG hGrow hMap (by omega) (by omega)
  rw [hIndex3, hTwo] at hBoundTwo
  have hBoundThree := growing_left_digit_bound G E U (i - 3)
    hG hGrow hMap (by omega) (by omega)
  rw [hIndex5, hThree] at hBoundThree
  have hReflectedLarge :
      10 * backCarry G U (i - 1) + 8 ≤ G (i - 1) + backCarry G U i := by
    omega
  have hBackPrevious : backCarry G U (i - 1) = 0 := by
    by_cases hOneBack : backCarry G U (i - 1) = 1
    · have hPrevious : G (i - 1) = 17 := by omega
      have hPreviousLow : carry G (i - 1) = 0 := by omega
      have hLow : carry G i = 1 := by omega
      have hPreviousPrevious : G (i - 2) = 9 := by omega
      omega
    · omega
  have hLow : carry G i = 0 := by
    by_cases hOneLow : carry G i = 1
    · have hPrevious : G (i - 1) = 9 := by omega
      have hPreviousLow : carry G (i - 1) = 1 := by omega
      have hBack : backCarry G U i = 0 := by omega
      have hPreviousPrevious : G (i - 2) = 17 := by omega
      have hBackPreviousPrevious : backCarry G U (i - 2) = 1 := by omega
      have hBackThird : backCarry G U (i - 3) = 1 := by omega
      have hThird : G (i - 3) = 9 := by omega
      have hLowPreviousPrevious : carry G (i - 2) = 0 := by omega
      omega
    · omega
  have hPrevious : G (i - 1) = 7 := by omega
  have hPreviousLow : carry G (i - 1) = 0 := by omega
  have hBack : backCarry G U i = 1 := by omega
  have hCurrent : G i = 9 := by omega
  have hNextLow : carry G (i + 1) = 0 := by omega
  have hNextBack : backCarry G U (i + 1) = 1 := by omega
  have hPreviousPrevious : G (i - 2) = 0 := by omega
  exact ⟨hPreviousPrevious, hPrevious, hCurrent, hPreviousLow,
    hBackPrevious, hLow, hBack, hNextLow, hNextBack⟩

/-- The growing-nine obstruction is applied at the actual next cut.
The allowed endpoint i+1=U is retained. -/
theorem growing_seven_triple_seventeen_reflected_zero
    (G E : Nat → Nat) (U i : Nat)
    (hG : Admissible U G) (hE : Admissible (U + 1) E)
    (hGrow : carry G U = 1)
    (hMap : ∀ n, n < U + 1 → nextColumns G U n = E n)
    (hi4 : 4 ≤ i) (hiU : i < U)
    (hOne : E (i - 1) = 7) (hTwo : E (i - 2) = 7)
    (hThree : E (i - 3) = 7) (hSeventeen : E i = 17) :
    G (i - 2) = 0 ∧ G (i - 1) = 7 ∧ G i = 9 ∧
      carry G (i - 1) = 0 ∧ backCarry G U (i - 1) = 0 ∧
      carry G i = 0 ∧ backCarry G U i = 1 ∧
      carry G (i + 1) = 0 ∧ backCarry G U (i + 1) = 1 ∧
      carry E (i + 1) = 1 ∧ backCarry E (U + 1) (i + 1) = 0 := by
  obtain ⟨hZero, hSeven, hNine, hPrevLow, hPrevBack,
    hLow, hBack, hNextLow, hNextBack⟩ :=
    growing_seventeen_predecessors G E U i hG hGrow hMap
      hi4 hiU hOne hTwo hThree hSeventeen
  have hELowBit := carry_bounded E (U + 1) hE.2.2.1 i (by omega)
  have hELowNext : carry E (i + 1) = 1 := by
    change (E i + carry E i) / 10 = 1
    rw [hSeventeen]
    omega
  have hEBackBit := backCarry_bounded E (U + 1) (i + 1) hE.2.2.1
  have hEBackNext : backCarry E (U + 1) (i + 1) = 0 := by
    by_cases hOneBack : backCarry E (U + 1) (i + 1) = 1
    · have hCut :
          Direct196Nongrowth.KFourGrowingNineHighObstruction.GrowingNineHighCut
            G E U (i + 1) := by
        refine ⟨?_, hNextLow, ?_, hELowNext, ?_⟩
        · simpa only [Nat.add_sub_cancel] using hNine
        · simpa only [backCarry] using hNextBack
        · simpa only [backCarry] using hOneBack
      exact False.elim
        (Direct196Nongrowth.KFourGrowingNineHighObstruction.growing_nine_high_cut_impossible
          G E U (i + 1) hG hE hGrow hMap (by omega) (by omega) hCut)
    · omega
  exact ⟨hZero, hSeven, hNine, hPrevLow, hPrevBack, hLow, hBack,
    hNextLow, hNextBack, hELowNext, hEBackNext⟩

/-- A genuine growing edge cannot emit the consecutive columns 0,3,14.
Only the true carries and these three columns are used. -/
private theorem growing_zero_three_next_bound
    (A B : Nat → Nat) (V i : Nat)
    (hA : Admissible V A) (hGrow : carry A V = 1)
    (hMap : ∀ n, n < V + 1 → nextColumns A V n = B n)
    (hi3 : 3 ≤ i) (hiV : i < V)
    (hZero : B (i - 2) = 0) (hThree : B (i - 1) = 3) :
    B i ≤ 13 := by
  have hIndex1 : i - 2 + 1 = i - 1 := by omega
  have hIndex2 : i - 1 + 1 = i := by omega
  have hIndex3 : i - 1 - 1 = i - 2 := by omega
  have alpp := carry_bounded A V hA.2.2.1 (i - 2) (by omega)
  have alp := carry_bounded A V hA.2.2.1 (i - 1) (by omega)
  have al := carry_bounded A V hA.2.2.1 i (by omega)
  have abpp := backCarry_bounded A V (i - 2) hA.2.2.1
  have abp := backCarry_bounded A V (i - 1) hA.2.2.1
  have ab := backCarry_bounded A V i hA.2.2.1
  have aLpp : carry A (i - 1) =
      (A (i - 2) + carry A (i - 2)) / 10 := by
    simpa only [hIndex1] using
      (show carry A (i - 2 + 1) =
        (A (i - 2) + carry A (i - 2)) / 10 from rfl)
  have aLp : carry A i =
      (A (i - 1) + carry A (i - 1)) / 10 := by
    simpa only [hIndex2] using
      (show carry A (i - 1 + 1) =
        (A (i - 1) + carry A (i - 1)) / 10 from rfl)
  have aL : carry A (i + 1) = (A i + carry A i) / 10 := rfl
  have aRpp := backward A V (i - 2) hA (by omega)
  rw [hIndex1] at aRpp
  have aRp := backward A V (i - 1) hA (by omega)
  rw [hIndex2] at aRp
  have aLppBounds := escape_quotient_bounds
    (A (i - 2) + carry A (i - 2)) (carry A (i - 1)) aLpp
  have aLpBounds := escape_quotient_bounds
    (A (i - 1) + carry A (i - 1)) (carry A i) aLp
  have aLBounds := escape_quotient_bounds
    (A i + carry A i) (carry A (i + 1)) aL
  have aRppBounds := escape_quotient_bounds
    (A (i - 2) + backCarry A V (i - 1))
    (backCarry A V (i - 2)) aRpp
  have aRpBounds := escape_quotient_bounds
    (A (i - 1) + backCarry A V i)
    (backCarry A V (i - 1)) aRp
  have hZeroBound := growing_left_digit_bound A B V (i - 2)
    hA hGrow hMap (by omega) (by omega)
  rw [hIndex1, hZero] at hZeroBound
  have hZeroDigit :
      A (i - 2) + carry A (i - 2) = 10 * carry A (i - 1) := by omega
  have hPrev := growing A B V (i - 1) hA hGrow hMap
    (by omega) (by omega)
  rw [hIndex2, hIndex3, hThree] at hPrev
  have hSameFirst : backCarry A V (i - 2) = carry A (i - 1) := by omega
  have hSmallDigit :
      10 * carry A i + 2 ≤ A (i - 1) + carry A (i - 1) ∧
      A (i - 1) + carry A (i - 1) ≤ 10 * carry A i + 3 := by omega
  have hSameSecond : backCarry A V (i - 1) = carry A i := by omega
  have hAt := growing A B V i hA hGrow hMap (by omega) hiV
  omega

/-- Every surviving B triple retains its actual forward and reflected
carry ports. The otherwise possible 0,3,14 triple is absent. -/
def SeventeenSourceCases (B : Nat → Nat) (U i : Nat) : Prop :=
  (B (i - 2) = 0 ∧ B (i - 1) = 3 ∧ B i = 9 ∧
    carry B (i - 2) = 0 ∧ backCarry B U (i - 2) = 0 ∧
    carry B (i - 1) = 0 ∧ backCarry B U (i - 1) = 0 ∧
    carry B i = 0 ∧ backCarry B U i = 1 ∧
    carry B (i + 1) = 0 ∧ backCarry B U (i + 1) = 1) ∨
  (B (i - 2) = 9 ∧ B (i - 1) = 13 ∧
    carry B (i - 2) = 1 ∧ backCarry B U (i - 2) = 1 ∧
    carry B (i - 1) = 1 ∧ backCarry B U (i - 1) = 1 ∧
    carry B i = 1 ∧ backCarry B U i = 0 ∧
    backCarry B U (i + 1) = 0 ∧
    ((B i = 4 ∧ carry B (i + 1) = 0) ∨
      (B i = 9 ∧ carry B (i + 1) = 1))) ∨
  (B (i - 2) = 10 ∧ B (i - 1) = 3 ∧ B i = 4 ∧
    carry B (i - 2) = 0 ∧ backCarry B U (i - 2) = 1 ∧
    carry B (i - 1) = 1 ∧ backCarry B U (i - 1) = 0 ∧
    carry B i = 0 ∧ backCarry B U i = 0 ∧
    carry B (i + 1) = 0 ∧ backCarry B U (i + 1) = 1)

private theorem coupled_zero_seven_nine_source_cases
    (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hi3 : 3 ≤ i) (hiV : i < V)
    (hZero : G (i - 2) = 0) (hSeven : G (i - 1) = 7)
    (hNine : G i = 9) : SeventeenSourceCases B U i := by
  have hB := hC.outgoing.source_admissible
  have hWidth := hC.width
  have hiU : i < U := by omega
  have hIndex1 : i - 2 + 1 = i - 1 := by omega
  have hIndex2 : i - 1 + 1 = i := by omega
  have blpp := carry_bounded B U hB.2.2.1 (i - 2) (by omega)
  have blp := carry_bounded B U hB.2.2.1 (i - 1) (by omega)
  have bl := carry_bounded B U hB.2.2.1 i (by omega)
  have bln := carry_bounded B U hB.2.2.1 (i + 1) (by omega)
  have bbpp := backCarry_bounded B U (i - 2) hB.2.2.1
  have bbp := backCarry_bounded B U (i - 1) hB.2.2.1
  have bb := backCarry_bounded B U i hB.2.2.1
  have bbn := backCarry_bounded B U (i + 1) hB.2.2.1
  have bLpp : carry B (i - 1) =
      (B (i - 2) + carry B (i - 2)) / 10 := by
    simpa only [hIndex1] using
      (show carry B (i - 2 + 1) =
        (B (i - 2) + carry B (i - 2)) / 10 from rfl)
  have bLp : carry B i =
      (B (i - 1) + carry B (i - 1)) / 10 := by
    simpa only [hIndex2] using
      (show carry B (i - 1 + 1) =
        (B (i - 1) + carry B (i - 1)) / 10 from rfl)
  have bL : carry B (i + 1) = (B i + carry B i) / 10 := rfl
  have bRpp := backward B U (i - 2) hB (by omega)
  rw [hIndex1] at bRpp
  have bRp := backward B U (i - 1) hB (by omega)
  rw [hIndex2] at bRp
  have bR := backward B U i hB hiU
  have bLppBounds := escape_quotient_bounds
    (B (i - 2) + carry B (i - 2)) (carry B (i - 1)) bLpp
  have bLpBounds := escape_quotient_bounds
    (B (i - 1) + carry B (i - 1)) (carry B i) bLp
  have bLBounds := escape_quotient_bounds
    (B i + carry B i) (carry B (i + 1)) bL
  have bRppBounds := escape_quotient_bounds
    (B (i - 2) + backCarry B U (i - 1))
    (backCarry B U (i - 2)) bRpp
  have bRpBounds := escape_quotient_bounds
    (B (i - 1) + backCarry B U i) (backCarry B U (i - 1)) bRp
  have bRBounds := escape_quotient_bounds
    (B i + backCarry B U (i + 1)) (backCarry B U i) bR
  have bepp := nongrowing B G U (i - 2) hB
    hC.outgoing.source_nongrowing hC.outgoing.source_columns (by omega)
  rw [hIndex1, hZero] at bepp
  have bep := nongrowing B G U (i - 1) hB
    hC.outgoing.source_nongrowing hC.outgoing.source_columns (by omega)
  rw [hIndex2, hSeven] at bep
  have be := nongrowing B G U i hB
    hC.outgoing.source_nongrowing hC.outgoing.source_columns hiU
  rw [hNine] at be
  have hFirstCases : B (i - 2) = 0 ∨ B (i - 2) = 9 ∨ B (i - 2) = 10 := by
    omega
  unfold SeventeenSourceCases
  rcases hFirstCases with hFirst | hFirst | hFirst
  · have hSecond : B (i - 1) = 3 := by omega
    have hAmap : ∀ n, n < V + 1 → nextColumns A V n = B n := by
      intro n hn
      exact hC.incoming_columns n (by omega)
    have hUpper := growing_zero_three_next_bound A B V i
      hC.incoming_admissible hC.incoming_growing hAmap hi3 hiV hFirst hSecond
    apply Or.inl
    omega
  · apply Or.inr
    apply Or.inl
    omega
  · apply Or.inr
    apply Or.inr
    omega

/-- Correlated physical ancestors of the remaining first-escape value17. -/
def SeventeenAncestorCut (B G E : Nat → Nat) (U i : Nat) : Prop :=
  G (i - 2) = 0 ∧ G (i - 1) = 7 ∧ G i = 9 ∧
    carry G (i - 1) = 0 ∧ backCarry G U (i - 1) = 0 ∧
    carry G i = 0 ∧ backCarry G U i = 1 ∧
    carry G (i + 1) = 0 ∧ backCarry G U (i + 1) = 1 ∧
    carry E (i + 1) = 1 ∧ backCarry E (U + 1) (i + 1) = 0 ∧
    SeventeenSourceCases B U i

theorem seventeen_ancestor_cut
    (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hi4 : 4 ≤ i) (hHalf : 2 * i < U + 1)
    (hOne : E (i - 1) = 7) (hTwo : E (i - 2) = 7)
    (hThree : E (i - 3) = 7) (hSeventeen : E i = 17) :
    SeventeenAncestorCut B G E U i := by
  have hiU : i < U := by omega
  have hWidth := hC.width
  have hiV : i < V := by omega
  obtain ⟨hZero, hSeven, hNine, hPrevLow, hPrevBack,
    hLow, hBack, hNextLow, hNextBack, hELow, hEBack⟩ :=
    growing_seven_triple_seventeen_reflected_zero G E U i
      hC.outgoing.middle_admissible hC.final_low.admissible
      hC.outgoing.middle_growing hC.outgoing.middle_columns
      hi4 hiU hOne hTwo hThree hSeventeen
  have hSource := coupled_zero_seven_nine_source_cases A B G E V U i
    hC (by omega) hiV hZero hSeven hNine
  exact ⟨hZero, hSeven, hNine, hPrevLow, hPrevBack, hLow, hBack,
    hNextLow, hNextBack, hELow, hEBack, hSource⟩

/-- The old existential escape is retained literally. The added
universal clause applies to that same escape and never selects a second
witness or assumes a post-departure band. -/
def SevenRunWithSeventeenPorts
    (B G E : Nat → Nat) (U j k : Nat) : Prop :=
  SevenRunWithoutEighteen E (U + 1) j k ∧
    ∀ r, j + 2 ≤ r → r ≤ k → 2 * r < U + 1 →
      (∀ i, j + 1 ≤ i → i < r → E i = 7) →
      E r = 17 → j + 4 ≤ r ∧ SeventeenAncestorCut B G E U r

theorem seven_run_with_seventeen_ports
    (Y A B G E : Nat → Nat) (V U j k : Nat)
    (hC : CoupledRows A B G E V U) (hj : 3 ≤ j)
    (hStart : E j = 7) (hPorts : FourteenSevenNext Y A B G E V U j)
    (hRun : SevenRunWithoutEighteen E (U + 1) j k) :
    SevenRunWithSeventeenPorts B G E U j k := by
  refine ⟨hRun, ?_⟩
  intro r hr _hrk hHalf hBand hSeventeen
  have hrU : r < U := by omega
  have hNotShort : r ≠ j + 2 := by
    intro hShort
    have hPreviousIndex : r - 1 = j + 1 := by omega
    have hLow : carry G r = 1 := by
      simpa only [hShort, Nat.add_assoc] using hPorts.middle_low_after
    have hBack : backCarry G U r = 1 := by
      simpa only [hShort, Nat.add_assoc] using hPorts.middle_back_after
    have hPrevious : G (r - 1) = 9 := by
      simpa only [hPreviousIndex] using hPorts.middle_next
    have hPreviousBack : backCarry G U (r - 1) = 1 := by
      simpa only [hPreviousIndex] using hPorts.middle_back_next
    have hAt := growing G E U r hC.outgoing.middle_admissible
      hC.outgoing.middle_growing hC.outgoing.middle_columns (by omega) hrU
    rw [hSeventeen, hLow, hBack, hPrevious, hPreviousBack] at hAt
    have hForward := escape_quotient_bounds
      (G r + carry G r) (carry G (r + 1)) (by rfl)
    omega
  have hLong : j + 3 ≤ r := by omega
  have hOne : E (r - 1) = 7 := hBand (r - 1) (by omega) (by omega)
  have hTwo : E (r - 2) = 7 := hBand (r - 2) (by omega) (by omega)
  have hThree : E (r - 3) = 7 := by
    by_cases hAtStart : r - 3 = j
    · simpa only [hAtStart] using hStart
    · exact hBand (r - 3) (by omega) (by omega)
  have hAncestor := seventeen_ancestor_cut A B G E V U r
    hC (by omega) hHalf hOne hTwo hThree hSeventeen
  have hFour : j + 4 ≤ r := by
    have hZero := hAncestor.1
    have hNine := hPorts.middle_next
    by_cases hEq : r = j + 3
    · have hIndex : r - 2 = j + 1 := by omega
      rw [hIndex] at hZero
      omega
    · omega
  exact ⟨hFour, hAncestor⟩

#print axioms growing_seven_triple_seventeen_reflected_zero
#print axioms SeventeenSourceCases
#print axioms SeventeenAncestorCut
#print axioms seventeen_ancestor_cut
#print axioms SevenRunWithSeventeenPorts
#print axioms seven_run_with_seventeen_ports

end Direct196Nongrowth.KFourUnitFourYHighDownstreamCore
