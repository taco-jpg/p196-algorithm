import P196.Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
import P196.Direct196Nongrowth.KFourUnitFourExitSixCore

/-! Coupled E4/E0 refinements on the SAME growing X, nongrowing B,
growing G, and full final-low E word. All statements in this author
packet remain SOURCE_ONLY_UNCOMPILED. -/
namespace Direct196Nongrowth.KFourUnitFourCoupledExitCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore

set_option autoImplicit false
set_option Elab.async false

structure CoupledRows (A B G E : Nat → Nat) (V U : Nat) : Prop where
  incoming_admissible : Admissible V A
  incoming_growing : carry A V = 1
  width : U = V + 1
  incoming_columns : ∀ k, k < U → nextColumns A V k = B k
  outgoing : SameEdges B G E U
  final_low : LowWordContext E (U + 1)

/-- Only fields already retained by the first-departure result. -/
structure RetainedDeparture (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming_cut : IncomingNineCut A V i
  incoming_lower : 4 ≤ A i
  incoming_upper : A i ≤ 8
  incoming_next_low : carry A (i + 1) = 0
  source_value : B i = A i + 10
  emitted_balance : E i + 9 = 2 * A i + backCarry B U (i + 1)
  source_cut : NineCut B G U i
  exit : NineExit B G E U i
  low_cut : TripleLowCut E (U + 1) i

structure FourLowerNext (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming_current : A i = 6
  middle_current : G i = 13
  source_back_next : backCarry B U (i + 1) = 1
  output_next : E (i + 1) = 9
  source_next : B (i + 1) = 12
  source_low_after : carry B (i + 1 + 1) = 1
  source_back_after : backCarry B U (i + 1 + 1) = 0
  middle_next : G (i + 1) = 5
  middle_low_after : carry G (i + 1 + 1) = 0
  middle_back_next : backCarry G U (i + 1) = 0
  incoming_cases :
    (A (i + 1) = 6 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
    (A (i + 1) = 15 ∧ carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1)
  output_cut_after : TripleNineCut E (U + 1) (i + 1 + 1)

structure ReverseNineCut (A B G : Nat → Nat) (V U i : Nat) : Prop where
  incoming_low : carry A i = 0
  incoming_back : backCarry A V i = 1
  previous_incoming : A (i - 1) = 9
  source_low : carry B i = 1
  source_back : backCarry B U i = 0
  middle_low : carry G i = 1
  middle_back : backCarry G U i = 1
  previous_middle : G (i - 1) = 9

structure ZeroNext (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming_current : A i = 4
  middle_current : G i = 9
  incoming_next : A (i + 1) = 9
  incoming_low_after : carry A (i + 1 + 1) = 0
  incoming_back_next : backCarry A V (i + 1) = 1
  incoming_back_after : backCarry A V (i + 1 + 1) = 1
  source_next : B (i + 1) = 14
  source_low_after : carry B (i + 1 + 1) = 1
  middle_next : G (i + 1) = 9 + backCarry B U (i + 1 + 1)
  middle_low_after : carry G (i + 1 + 1) = 1
  middle_back_next : backCarry G U (i + 1) = 1
  output_next : E (i + 1) = backCarry B U (i + 1 + 1)
  output_bound : E (i + 1) ≤ 1
  reverse_entry : E (i + 1) = 0 → ReverseNineCut A B G V U (i + 1 + 1)

private theorem quotient_bounds (n c : Nat) (h : c = n / 10) :
    10 * c ≤ n ∧ n ≤ 10 * c + 9 := by
  have hm := Nat.mod_lt n (by decide : 0 < 10)
  have he := Nat.mod_add_div n 10
  rw [← h] at he
  omega

private theorem backward (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

private theorem nongrowing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hz : carry q L = 0)
    (hm : ∀ k, k < L → nextColumns q L k = r k) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [hm i hi, backCarry, idx] using h

private theorem growing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ k, k < L + 1 → nextColumns q L k = r k)
    (hi0 : 0 < i) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have idx : L - (i - 1) = L - i + 1 := by omega
  simpa only [hm i (by omega), backCarry, idx] using h

private theorem incoming_map (A B G E : Nat → Nat) (V U : Nat)
    (hC : CoupledRows A B G E V U) :
    ∀ k, k < V + 1 → nextColumns A V k = B k := by
  intro k hk
  exact hC.incoming_columns k (by have h := hC.width; omega)

private theorem at_next_growing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ k, k < L + 1 → nextColumns q L k = r k)
    (hi : i + 1 < L) :
    r (i + 1) + 10 * (carry q (i + 1 + 1) + backCarry q L i) =
      q (i + 1) + q i + carry q (i + 1) + backCarry q L (i + 1) := by
  have h := growing q r L (i + 1) ha hg hm (by omega) hi
  simpa only [Nat.add_sub_cancel] using h

/-- At an emitted-four departure the upper G14 orientation is impossible.
The lower G5/B12 orientation retains both true X carry allocations. -/
theorem four_departure_lower (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 + 1 < V) (hfour : E i = 4) :
    FourLowerNext A B G E V U i := by
  have hwidth := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have hg := hC.outgoing.middle_admissible
  have hmA := incoming_map A B G E V U hC
  have bb1 := backCarry_bounded B U (i + 1) hb.2.2.1
  have hemit := hD.emitted_balance
  rw [hfour] at hemit
  have hA6 : A i = 6 := by omega
  have hBb1 : backCarry B U (i + 1) = 1 := by omega
  have hG13 : G i = 13 := by
    have h := hD.exit.middle_balance
    rw [hfour] at h
    omega
  have hfirst := (four_or_nine_enters_tail E (U + 1) i hC.final_low
    (by omega) hD.low_cut (Or.inl hfour)).1
  have ge := at_next_growing G E U i hg hC.outgoing.middle_growing
    hC.outgoing.middle_columns (by omega)
  rw [hD.source_cut.middle_back, hD.exit.middle_next_low, hG13] at ge
  have gq : carry G (i + 1 + 1) = (G (i + 1) + 1) / 10 := by
    change (G (i + 1) + carry G (i + 1)) / 10 = (G (i + 1) + 1) / 10
    rw [hD.exit.middle_next_low]
  have gQ := quotient_bounds (G (i + 1) + 1) (carry G (i + 1 + 1)) gq
  have gb1 := backCarry_bounded G U (i + 1) hg.2.2.1
  have gb2 := backCarry_bounded G U (i + 1 + 1) hg.2.2.1
  have gr := backward G U (i + 1) hg (by omega)
  have gR := quotient_bounds (G (i + 1) + backCarry G U (i + 1 + 1))
    (backCarry G U (i + 1)) gr
  have gl2B := carry_bounded G U hg.2.2.1 (i + 1 + 1) (by omega)
  have hEupper : E (i + 1) ≤ 13 := by omega
  have hE9 : E (i + 1) = 9 := by
    by_cases h9 : E (i + 1) = 9
    · exact h9
    · have high := triple_nine_high_exit E (U + 1) (i + 1)
        hC.final_low (by omega) hfirst h9
      rcases high with h | h | h | h
      all_goals have hh := h.1; omega
  have hafter := (four_or_nine_enters_tail E (U + 1) (i + 1)
    hC.final_low (by omega) hfirst.1 (Or.inr hE9)).1
  have bnextB := hb.2.2.1 (i + 1) (by omega)
  have bb2 := backCarry_bounded B U (i + 1 + 1) hb.2.2.1
  have br := backward B U (i + 1) hb (by omega)
  rw [hBb1] at br
  have bR := quotient_bounds (B (i + 1) + backCarry B U (i + 1 + 1)) 1 br
  have bq : carry B (i + 1 + 1) = (B (i + 1) + 1) / 10 := by
    change (B (i + 1) + carry B (i + 1)) / 10 = (B (i + 1) + 1) / 10
    rw [hD.exit.source_next_low]
  have bQ := quotient_bounds (B (i + 1) + 1) (carry B (i + 1 + 1)) bq
  have hBl2 : carry B (i + 1 + 1) = 1 := by omega
  have be := nongrowing B G U (i + 1) hb hC.outgoing.source_nongrowing
    hC.outgoing.source_columns (by omega)
  rw [hBl2, hBb1, hD.exit.source_next_low] at be
  have ae := at_next_growing A B V i ha hC.incoming_growing hmA (by omega)
  rw [hD.incoming_cut.back, hD.incoming_next_low, hA6] at ae
  have anB := ha.2.2.1 (i + 1) (by omega)
  have ab1 := backCarry_bounded A V (i + 1) ha.2.2.1
  have ab2 := backCarry_bounded A V (i + 1 + 1) ha.2.2.1
  have ar := backward A V (i + 1) ha (by omega)
  have aR := quotient_bounds (A (i + 1) + backCarry A V (i + 1 + 1))
    (backCarry A V (i + 1)) ar
  have aq : carry A (i + 1 + 1) = A (i + 1) / 10 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = A (i + 1) / 10
    rw [hD.incoming_next_low, Nat.add_zero]
  have aQ := quotient_bounds (A (i + 1)) (carry A (i + 1 + 1)) aq
  have hnot14 : G (i + 1) ≠ 14 := by
    intro h14
    have hB16 : B (i + 1) = 16 := by omega
    have hBb2 : backCarry B U (i + 1 + 1) = 1 := by omega
    have hA9 : A (i + 1) = 9 := by omega
    have hAl2 : carry A (i + 1 + 1) = 0 := by omega
    have hAb1 : backCarry A V (i + 1) = 1 := by omega
    have hAb2 : backCarry A V (i + 1 + 1) = 1 := by omega
    have hGl2 : carry G (i + 1 + 1) = 1 := by omega
    have hGb1 : backCarry G U (i + 1) = 1 := by omega
    have ae2 := at_next_growing A B V (i + 1) ha hC.incoming_growing hmA hroom
    rw [hAl2, hAb1, hA9, hAb2] at ae2
    have aq2 : carry A (i + 1 + 1 + 1) = A (i + 1 + 1) / 10 := by
      change (A (i + 1 + 1) + carry A (i + 1 + 1)) / 10 = A (i + 1 + 1) / 10
      rw [hAl2, Nat.add_zero]
    have aQ2 := quotient_bounds (A (i + 1 + 1)) (carry A (i + 1 + 1 + 1)) aq2
    have hBsmall : B (i + 1 + 1) ≤ 9 := by omega
    have br2 := backward B U (i + 1 + 1) hb (by omega)
    rw [hBb2] at br2
    have bb3 := backCarry_bounded B U (i + 1 + 1 + 1) hb.2.2.1
    have bR2 := quotient_bounds (B (i + 1 + 1) + backCarry B U (i + 1 + 1 + 1)) 1 br2
    have hB9 : B (i + 1 + 1) = 9 := by omega
    have hBb3 : backCarry B U (i + 1 + 1 + 1) = 1 := by omega
    have hBl3 : carry B (i + 1 + 1 + 1) = 1 := by
      change (B (i + 1 + 1) + carry B (i + 1 + 1)) / 10 = 1
      simpa only [hB9, hBl2, Nat.reduceAdd, Nat.reduceDiv]
    have be2 := nongrowing B G U (i + 1 + 1) hb hC.outgoing.source_nongrowing
      hC.outgoing.source_columns (by omega)
    rw [hBl3, hBb2, hB9, hBl2, hBb3] at be2
    have hG0 : G (i + 1 + 1) = 0 := by omega
    have gr2 := backward G U (i + 1 + 1) hg (by omega)
    have gb3 := backCarry_bounded G U (i + 1 + 1 + 1) hg.2.2.1
    have gR2 := quotient_bounds (G (i + 1 + 1) + backCarry G U (i + 1 + 1 + 1))
      (backCarry G U (i + 1 + 1)) gr2
    have hGb2 : backCarry G U (i + 1 + 1) = 0 := by omega
    have hGl3 : carry G (i + 1 + 1 + 1) = 0 := by
      change (G (i + 1 + 1) + carry G (i + 1 + 1)) / 10 = 0
      simpa only [hG0, hGl2, Nat.reduceAdd, Nat.reduceDiv]
    have ge2 := at_next_growing G E U (i + 1) hg hC.outgoing.middle_growing
      hC.outgoing.middle_columns (by omega)
    rw [hGl3, hGb1, hG0, h14, hGl2, hGb2] at ge2
    have hE5 : E (i + 1 + 1) = 5 := by omega
    have er := backward E (U + 1) (i + 1 + 1) hC.final_low.admissible (by omega)
    have eb := backCarry_bounded E (U + 1) (i + 1 + 1 + 1) hC.final_low.admissible.2.2.1
    rw [hafter.2.1, hE5] at er
    have eR := quotient_bounds (5 + backCarry E (U + 1) (i + 1 + 1 + 1)) 1 er
    omega
  have hGcases :
      (G (i + 1) = 5 ∧ carry G (i + 1 + 1) = 0 ∧ backCarry G U (i + 1) = 0) ∨
      (G (i + 1) = 14 ∧ carry G (i + 1 + 1) = 1 ∧ backCarry G U (i + 1) = 1) := by
    by_cases hl0 : carry G (i + 1 + 1) = 0
    · exact Or.inl ⟨by omega, hl0, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  obtain ⟨hG5, hGl0, hGb0⟩ :
      G (i + 1) = 5 ∧ carry G (i + 1 + 1) = 0 ∧ backCarry G U (i + 1) = 0 := by
    rcases hGcases with h5 | h14
    · exact h5
    · exact False.elim (hnot14 h14.1)
  have hB12 : B (i + 1) = 12 := by omega
  have hBb0 : backCarry B U (i + 1 + 1) = 0 := by omega
  have alB := carry_bounded A V ha.2.2.1 (i + 1 + 1) (by omega)
  have hAcases :
      (A (i + 1) = 6 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
      (A (i + 1) = 15 ∧ carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1) := by
    by_cases hl0 : carry A (i + 1 + 1) = 0
    · exact Or.inl ⟨by omega, hl0, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  exact ⟨hA6, hG13, hBb1, hE9, hB12, hBl2, hBb0,
    hG5, hGl0, hGb0, hAcases, hafter⟩

/-- An emitted zero forces one incoming-nine cell and a complete
two-way successor. Only the zero successor enters the reverse-nine cut. -/
theorem zero_departure_next (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hroom : i + 1 < V) (hzero : E i = 0) :
    ZeroNext A B G E V U i := by
  have hwidth := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have hg := hC.outgoing.middle_admissible
  have hmA := incoming_map A B G E V U hC
  have bb1 := backCarry_bounded B U (i + 1) hb.2.2.1
  have hemit := hD.emitted_balance
  rw [hzero] at hemit
  have hA4 : A i = 4 := by omega
  have hBb1 : backCarry B U (i + 1) = 1 := by omega
  have hG9 : G i = 9 := by
    have h := hD.exit.middle_balance
    rw [hzero] at h
    omega
  have gr0 := backward G U i hg (by omega)
  rw [hD.source_cut.middle_back, hG9] at gr0
  have gb1 := backCarry_bounded G U (i + 1) hg.2.2.1
  have gr0B := quotient_bounds (9 + backCarry G U (i + 1)) 1 gr0
  have hGb1 : backCarry G U (i + 1) = 1 := by omega
  have gr := backward G U (i + 1) hg (by omega)
  rw [hGb1] at gr
  have gb2 := backCarry_bounded G U (i + 1 + 1) hg.2.2.1
  have grB := quotient_bounds
    (G (i + 1) + backCarry G U (i + 1 + 1)) 1 gr
  have hGn9 : 9 ≤ G (i + 1) := by omega
  have br := backward B U (i + 1) hb (by omega)
  rw [hBb1] at br
  have bb2 := backCarry_bounded B U (i + 1 + 1) hb.2.2.1
  have brB := quotient_bounds
    (B (i + 1) + backCarry B U (i + 1 + 1)) 1 br
  have bnB := hb.2.2.1 (i + 1) (by omega)
  have bq : carry B (i + 1 + 1) = (B (i + 1) + 1) / 10 := by
    change (B (i + 1) + carry B (i + 1)) / 10 = (B (i + 1) + 1) / 10
    rw [hD.exit.source_next_low]
  have bqB := quotient_bounds (B (i + 1) + 1) (carry B (i + 1 + 1)) bq
  have hBl2 : carry B (i + 1 + 1) = 1 := by omega
  have be := nongrowing B G U (i + 1) hb hC.outgoing.source_nongrowing
    hC.outgoing.source_columns (by omega)
  rw [hBl2, hBb1, hD.exit.source_next_low] at be
  have hBn14 : 14 ≤ B (i + 1) := by omega
  have ae := at_next_growing A B V i ha hC.incoming_growing hmA hroom
  rw [hD.incoming_cut.back, hD.incoming_next_low, hA4] at ae
  have anB := ha.2.2.1 (i + 1) hroom
  have ab1 := backCarry_bounded A V (i + 1) ha.2.2.1
  have ab2 := backCarry_bounded A V (i + 1 + 1) ha.2.2.1
  have aq : carry A (i + 1 + 1) = A (i + 1) / 10 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = A (i + 1) / 10
    rw [hD.incoming_next_low, Nat.add_zero]
  have aqB := quotient_bounds (A (i + 1)) (carry A (i + 1 + 1)) aq
  have ar := backward A V (i + 1) ha hroom
  have arB := quotient_bounds (A (i + 1) + backCarry A V (i + 1 + 1))
    (backCarry A V (i + 1)) ar
  have hA9 : A (i + 1) = 9 := by omega
  have hAl2 : carry A (i + 1 + 1) = 0 := by omega
  have hAb1 : backCarry A V (i + 1) = 1 := by omega
  have hAb2 : backCarry A V (i + 1 + 1) = 1 := by omega
  have hB14 : B (i + 1) = 14 := by omega
  have hGn : G (i + 1) = 9 + backCarry B U (i + 1 + 1) := by omega
  have gq : carry G (i + 1 + 1) = (G (i + 1) + 1) / 10 := by
    change (G (i + 1) + carry G (i + 1)) / 10 = (G (i + 1) + 1) / 10
    rw [hD.exit.middle_next_low]
  have gqB := quotient_bounds (G (i + 1) + 1) (carry G (i + 1 + 1)) gq
  have hGl2 : carry G (i + 1 + 1) = 1 := by omega
  have ge := at_next_growing G E U i hg hC.outgoing.middle_growing
    hC.outgoing.middle_columns (by omega)
  rw [hGl2, hD.source_cut.middle_back, hG9, hD.exit.middle_next_low, hGb1] at ge
  have hEn : E (i + 1) = backCarry B U (i + 1 + 1) := by omega
  refine ⟨hA4, hG9, hA9, hAl2, hAb1, hAb2, hB14, hBl2,
    hGn, hGl2, hGb1, hEn, by omega, ?_⟩
  intro hz
  have hBb2 : backCarry B U (i + 1 + 1) = 0 := by omega
  have hGnext9 : G (i + 1) = 9 := by omega
  have hGb2 : backCarry G U (i + 1 + 1) = 1 := by omega
  refine ⟨hAl2, hAb2, ?_, hBl2, hBb2, hGl2, hGb2, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hA9
  · simpa only [Nat.add_sub_cancel] using hGnext9

/-- The first departure from the reverse-nine walk is an incoming high
cell, but its emitted E coefficient is still low. Both next reflected
bits remain present in the exact physical equations. -/
structure ReverseDeparture (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming_lower : 14 ≤ A i
  incoming_upper : A i ≤ 18
  incoming_next_low : carry A (i + 1) = 1
  source_relation : B i + 10 = A i
  source_lower : 4 ≤ B i
  source_upper : B i ≤ 8
  source_next_low : carry B (i + 1) = 0
  middle_value : G i = 2 * B i + 1 + backCarry B U (i + 1)
  middle_lower : 9 ≤ G i
  middle_upper : G i ≤ 18
  middle_next_low : carry G (i + 1) = 1
  emitted_balance : E i + 28 = 2 * A i + backCarry B U (i + 1)
  middle_balance : E i + 9 = G i
  emitted_upper : E i ≤ 9
  incoming_next_back_bit : backCarry A V (i + 1) ≤ 1
  source_next_back_bit : backCarry B U (i + 1) ≤ 1
  middle_next_back_bit : backCarry G U (i + 1) ≤ 1
  nine_orientation : G i = 9 → backCarry G U (i + 1) = 1

private theorem reverse_previous_back (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hp : q (i - 1) = 9) (hb : backCarry q L i = 1) :
    backCarry q L (i - 1) = 1 := by
  have h := backward q L (i - 1) ha (by omega)
  have idx : i - 1 + 1 = i := by omega
  simpa only [idx, hp, hb, Nat.reduceAdd, Nat.reduceDiv] using h

/-- One arbitrary physical nine preserves the reverse cut and emits
zero. The source-nine reflected orientation is forced, not selected. -/
theorem reverse_nine_continue (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hi0 : 0 < i) (hi : i < V)
    (hs : ReverseNineCut A B G V U i) (hA9 : A i = 9) :
    ReverseNineCut A B G V U (i + 1) ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 := by
  have hwidth := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have hg := hC.outgoing.middle_admissible
  have hmA := incoming_map A B G E V U hC
  have hAp := reverse_previous_back A V i ha hi0 hi hs.previous_incoming hs.incoming_back
  have hAl : carry A (i + 1) = 0 := by
    change (A i + carry A i) / 10 = 0
    simpa only [hA9, hs.incoming_low, Nat.reduceAdd, Nat.reduceDiv]
  have ar := backward A V i ha hi
  rw [hs.incoming_back, hA9] at ar
  have ab := backCarry_bounded A V (i + 1) ha.2.2.1
  have arB := quotient_bounds (9 + backCarry A V (i + 1)) 1 ar
  have hAb : backCarry A V (i + 1) = 1 := by omega
  have ae := growing A B V i ha hC.incoming_growing hmA hi0 hi
  rw [hAl, hAp, hA9, hs.previous_incoming, hs.incoming_low, hs.incoming_back] at ae
  have hB9 : B i = 9 := by omega
  have hBl : carry B (i + 1) = 1 := by
    change (B i + carry B i) / 10 = 1
    simpa only [hB9, hs.source_low, Nat.reduceAdd, Nat.reduceDiv]
  have br := backward B U i hb (by omega)
  rw [hs.source_back, hB9] at br
  have bb := backCarry_bounded B U (i + 1) hb.2.2.1
  have brB := quotient_bounds (9 + backCarry B U (i + 1)) 0 br
  have hBb : backCarry B U (i + 1) = 0 := by omega
  have be := nongrowing B G U i hb hC.outgoing.source_nongrowing
    hC.outgoing.source_columns (by omega)
  rw [hBl, hs.source_back, hB9, hs.source_low, hBb] at be
  have hG9 : G i = 9 := by omega
  have hGl : carry G (i + 1) = 1 := by
    change (G i + carry G i) / 10 = 1
    simpa only [hG9, hs.middle_low, Nat.reduceAdd, Nat.reduceDiv]
  have gr := backward G U i hg (by omega)
  rw [hs.middle_back, hG9] at gr
  have gb := backCarry_bounded G U (i + 1) hg.2.2.1
  have grB := quotient_bounds (9 + backCarry G U (i + 1)) 1 gr
  have hGb : backCarry G U (i + 1) = 1 := by omega
  have hGp := reverse_previous_back G U i hg hi0 (by omega)
    hs.previous_middle hs.middle_back
  have ge := growing G E U i hg hC.outgoing.middle_growing
    hC.outgoing.middle_columns hi0 (by omega)
  rw [hGl, hGp, hG9, hs.previous_middle, hs.middle_low, hs.middle_back] at ge
  have hE0 : E i = 0 := by omega
  refine ⟨⟨hAl, hAb, ?_, hBl, hBb, hGl, hGb, ?_⟩, hB9, hG9, hE0⟩
  · simpa only [Nat.add_sub_cancel] using hA9
  · simpa only [Nat.add_sub_cancel] using hG9

/-- A uniform physical walk for every valid length; no finite-width
search or bound on the number of source-nine pauses is used. -/
theorem reverse_nine_walk (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a)
    (hs : ReverseNineCut A B G V U a) (hroom : a + n ≤ V)
    (hband : ∀ i, a ≤ i → i < a + n → A i = 9) :
    ReverseNineCut A B G V U (a + n) ∧
      (∀ i, a ≤ i → i < a + n →
        A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧ ReverseNineCut A B G V U i) := by
  revert hroom hband
  induction n with
  | zero =>
      intro hroom hband
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro i hi hi'; omega
  | succ n ih =>
      intro hroom hband
      obtain ⟨hcut, hprior⟩ := ih (by omega) (by
        intro i hi hi'; exact hband i hi (by omega))
      have hA := hband (a + n) (by omega) (by omega)
      obtain ⟨hnext, hB, hG, hE⟩ := reverse_nine_continue A B G E V U (a + n)
        hC (by omega) (by omega) hcut hA
      refine ⟨?_, ?_⟩
      · simpa only [Nat.add_assoc] using hnext
      · intro i hi hi'
        by_cases hlt : i < a + n
        · exact hprior i hi hlt
        · have heq : i = a + n := by omega
          simpa only [heq] using
            (show A (a + n) = 9 ∧ B (a + n) = 9 ∧ G (a + n) = 9 ∧
              E (a + n) = 0 ∧ ReverseNineCut A B G V U (a + n) from
              ⟨hA, hB, hG, hE, hcut⟩)

/-- The complete first departure from the reverse-nine state. In
particular, a high E cell cannot be this departure itself. -/
theorem reverse_nine_departure (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hi0 : 0 < i) (hi : i < V)
    (hs : ReverseNineCut A B G V U i) (hne : A i ≠ 9) :
    ReverseDeparture A B G E V U i := by
  have hwidth := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have hg := hC.outgoing.middle_admissible
  have hmA := incoming_map A B G E V U hC
  have hAp := reverse_previous_back A V i ha hi0 hi hs.previous_incoming hs.incoming_back
  have ar := backward A V i ha hi
  rw [hs.incoming_back] at ar
  have ab := backCarry_bounded A V (i + 1) ha.2.2.1
  have arB := quotient_bounds (A i + backCarry A V (i + 1)) 1 ar
  have aB := ha.2.2.1 i hi
  have ha10 : 10 ≤ A i := by omega
  have aq : carry A (i + 1) = A i / 10 := by
    change (A i + carry A i) / 10 = A i / 10
    rw [hs.incoming_low, Nat.add_zero]
  have aqB := quotient_bounds (A i) (carry A (i + 1)) aq
  have hAl : carry A (i + 1) = 1 := by omega
  have ae := growing A B V i ha hC.incoming_growing hmA hi0 hi
  rw [hAl, hAp, hs.previous_incoming, hs.incoming_low, hs.incoming_back] at ae
  have hBA : B i + 10 = A i := by omega
  have hB8 : B i ≤ 8 := by omega
  have bq : carry B (i + 1) = (B i + 1) / 10 := by
    change (B i + carry B i) / 10 = (B i + 1) / 10
    rw [hs.source_low]
  have hBl : carry B (i + 1) = 0 := by
    rw [bq]
    exact Nat.div_eq_of_lt (by omega)
  have be := nongrowing B G U i hb hC.outgoing.source_nongrowing
    hC.outgoing.source_columns (by omega)
  rw [hBl, hs.source_back, hs.source_low] at be
  have bb := backCarry_bounded B U (i + 1) hb.2.2.1
  have gr := backward G U i hg (by omega)
  rw [hs.middle_back] at gr
  have gb := backCarry_bounded G U (i + 1) hg.2.2.1
  have grB := quotient_bounds (G i + backCarry G U (i + 1)) 1 gr
  have gB := hg.2.2.1 i (by omega)
  have hG9 : 9 ≤ G i := by omega
  have hB4 : 4 ≤ B i := by omega
  have gq : carry G (i + 1) = (G i + 1) / 10 := by
    change (G i + carry G i) / 10 = (G i + 1) / 10
    rw [hs.middle_low]
  have gqB := quotient_bounds (G i + 1) (carry G (i + 1)) gq
  have hGl : carry G (i + 1) = 1 := by omega
  have hGp := reverse_previous_back G U i hg hi0 (by omega)
    hs.previous_middle hs.middle_back
  have ge := growing G E U i hg hC.outgoing.middle_growing
    hC.outgoing.middle_columns hi0 (by omega)
  rw [hGl, hGp, hs.previous_middle, hs.middle_low, hs.middle_back] at ge
  refine ⟨by omega, aB, hAl, hBA, hB4, hB8, hBl, by omega,
    hG9, gB, hGl, by omega, by omega, by omega, ab, bb, gb, ?_⟩
  intro h9
  omega

/-- The retained later high forces a genuine first incoming departure
strictly earlier. The induction retains every cut on an arbitrary
reverse-nine interval; the departure still emits at most nine. -/
theorem reverse_first_exit_before_high (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a)
    (hroom : a + n < V) (hs : ReverseNineCut A B G V U a)
    (hhigh : 10 ≤ E (a + n)) :
    ∃ m, a ≤ m ∧ m < a + n ∧ ReverseNineCut A B G V U m ∧
      ReverseDeparture A B G E V U m ∧
      (∀ i, a ≤ i → i < m →
        A i = 9 ∧ B i = 9 ∧ G i = 9 ∧ E i = 0 ∧ ReverseNineCut A B G V U i) := by
  revert ha0 hroom hs hhigh
  induction n generalizing a with
  | zero =>
      intro ha0 hroom hs hhigh
      have hi : a < V := by omega
      by_cases h9 : A a = 9
      · have h := reverse_nine_continue A B G E V U a hC ha0 hi hs h9
        have he := h.2.2.2
        simp only [Nat.add_zero] at hhigh
        omega
      · have h := reverse_nine_departure A B G E V U a hC ha0 hi hs h9
        have he := h.emitted_upper
        simp only [Nat.add_zero] at hhigh
        omega
  | succ n ih =>
      intro ha0 hroom hs hhigh
      by_cases h9 : A a = 9
      · obtain ⟨hnext, hB, hG, hE⟩ :=
          reverse_nine_continue A B G E V U a hC ha0 (by omega) hs h9
        have hend : a + 1 + n = a + (n + 1) := by omega
        obtain ⟨m, hm0, hm1, hcut, hdep, hprior⟩ := ih (a + 1) (by omega)
          (by omega) hnext (by simpa only [hend] using hhigh)
        refine ⟨m, by omega, by omega, hcut, hdep, ?_⟩
        intro i hi hi'
        by_cases heq : i = a
        · simpa only [heq] using
            (show A a = 9 ∧ B a = 9 ∧ G a = 9 ∧ E a = 0 ∧
              ReverseNineCut A B G V U a from ⟨h9, hB, hG, hE, hs⟩)
        · exact hprior i (by omega) hi'
      · have hdep := reverse_nine_departure A B G E V U a hC ha0 (by omega) hs h9
        exact ⟨a, by omega, by omega, hs, hdep, by intro i hi hi'; omega⟩

#print axioms four_departure_lower
#print axioms zero_departure_next
#print axioms reverse_nine_continue
#print axioms reverse_nine_walk
#print axioms reverse_nine_departure
#print axioms reverse_first_exit_before_high

end Direct196Nongrowth.KFourUnitFourCoupledExitCore


