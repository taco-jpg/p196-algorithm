import P196.Direct196Nongrowth.KFourUnitFourSmallCouplingCore

/-! Exact normal form at the SAME first reverse-nine departure.
The ordinary B cut has opposite low/reflected carries, so its E6
theorem is not applied at this cut. The G-only proof dependency is
extracted explicitly, then combined with the retained zero interval.
SOURCE_ONLY_UNCOMPILED. No new row, selector, or finite-width search. -/
namespace Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

set_option autoImplicit false
set_option Elab.async false

/-- These are exactly the G fields used by the earlier successor bound.
No ordinary NineCut on B is supplied or inferred. -/
theorem middle_successor_lower (G E : Nat → Nat) (U i : Nat)
    (ha : Admissible U G) (hg : carry G U = 1)
    (hm : ∀ k, k < U + 1 → nextColumns G U k = E k)
    (hroom : i + 1 < U) (hback : backCarry G U i = 1)
    (hlow : carry G (i + 1) = 1) (hbalance : E i + 9 = G i) :
    E i ≤ E (i + 1) + 1 := by
  have h := next_column_overflow_interior G U (i + 1)
    (by omega) hroom ha.2.2.2.1 hg
  have idx : i + 1 - 1 = i := by omega
  have backIdx : U - (i + 1) + 1 = U - i := by omega
  have hbal : E (i + 1) +
      10 * (carry G (i + 1 + 1) + backCarry G U i) =
      G (i + 1) + G i + carry G (i + 1) + backCarry G U (i + 1) := by
    simpa only [hm (i + 1) (by omega), idx, backCarry, backIdx] using h
  rw [hback, hlow] at hbal
  have hq : carry G (i + 1 + 1) = (G (i + 1) + 1) / 10 := by
    change (G (i + 1) + carry G (i + 1)) / 10 = (G (i + 1) + 1) / 10
    rw [hlow]
  have hdiv := Nat.mod_add_div (G (i + 1) + 1) 10
  rw [← hq] at hdiv
  have hge := hbalance
  omega

/-- The whole-low E bound at six and the actual G successor bound
conflict in the reverse state as well. Its B carry orientation is retained. -/
theorem reverse_exit_ne_six (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < U) (hcut : TripleLowCut E (U + 1) i) :
    E i ≠ 6 := by
  intro h6
  have hupper := six_exit_next_le_four E (U + 1) i hC.final_low
    (by omega) hcut h6
  have hlower := middle_successor_lower G E U i
    hC.outgoing.middle_admissible hC.outgoing.middle_growing
    hC.outgoing.middle_columns hroom hs.middle_back hd.middle_next_low
    hd.middle_balance
  omega

/-- Nine correlated cells, encoded without selecting a reflected bit.
The source-nine orientation remains in the full old ReverseDeparture. -/
structure ReverseDigitForm (A B G E : Nat → Nat) (U i : Nat) : Prop where
  emitted_cases :
    E i = 0 ∨ E i = 1 ∨ E i = 2 ∨ E i = 3 ∨ E i = 4 ∨
      E i = 5 ∨ E i = 7 ∨ E i = 8 ∨ E i = 9
  incoming_value : A i = 14 + E i / 2
  source_value : B i = 4 + E i / 2
  reflected_value : backCarry B U (i + 1) = E i % 2
  middle_value : G i = E i + 9
  excluded_pair : ¬ (A i = 17 ∧ backCarry B U (i + 1) = 0)

/-- This arithmetic projection is exhaustive relative to the retained
physical departure. It does not assert existence of any complete word. -/
theorem reverse_digit_form (A B G E : Nat → Nat) (V U i : Nat)
    (hd : ReverseDeparture A B G E V U i) (hne : E i ≠ 6) :
    ReverseDigitForm A B G E U i := by
  have hb := hd.source_next_back_bit
  have he := hd.emitted_balance
  have hs := hd.source_relation
  have hm := hd.middle_balance
  have hu := hd.emitted_upper
  have hmod := Nat.mod_lt (E i) (by decide : 0 < 2)
  have hdiv := Nat.mod_add_div (E i) 2
  have hr : backCarry B U (i + 1) = E i % 2 := by omega
  have ha : A i = 14 + E i / 2 := by omega
  have hsource : B i = 4 + E i / 2 := by omega
  refine ⟨?_, ha, hsource, hr, by omega, ?_⟩
  · omega
  · rintro ⟨h17, h0⟩
    apply hne
    omega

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

structure ReverseZeroReturn (A B G : Nat → Nat) (V U i : Nat) : Prop where
  incoming_next : A (i + 1) = 9
  source_next : B (i + 1) = 4
  middle_next : G (i + 1) = 9
  incoming_low_after : carry A (i + 1 + 1) = 1
  incoming_back_next : backCarry A V (i + 1) = 0
  incoming_back_after : backCarry A V (i + 1 + 1) = 0
  source_low_after : carry B (i + 1 + 1) = 0
  source_back_after : backCarry B U (i + 1 + 1) = 1
  middle_low_after : carry G (i + 1 + 1) = 1
  middle_back_after : backCarry G U (i + 1 + 1) = 1
  incoming_cut : IncomingNineCut A V (i + 1 + 1)
  ordinary_cut : NineCut B G U (i + 1 + 1)

/-- If the reverse departure emits zero and its successor also emits
zero, two actual cells return to the original carry state. This is a
conditional transition, not an assertion that the successor is zero. -/
theorem reverse_zero_return (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) (hzero : E i = 0) (hnext : E (i + 1) = 0) :
    ReverseZeroReturn A B G V U i := by
  have hwidth := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have hg := hC.outgoing.middle_admissible
  have hbalance := hd.emitted_balance
  have hbit := hd.source_next_back_bit
  have hrelation := hd.source_relation
  have hmiddle := hd.middle_balance
  have hA14 : A i = 14 := by omega
  have hB4 : B i = 4 := by omega
  have hG9 : G i = 9 := by omega
  have hBb0 : backCarry B U (i + 1) = 0 := by omega
  have hGb1 : backCarry G U (i + 1) = 1 := hd.nine_orientation hG9
  have ge := growing G E U (i + 1) hg hC.outgoing.middle_growing
    hC.outgoing.middle_columns (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at ge
  rw [hnext, hs.middle_back, hG9, hd.middle_next_low, hGb1] at ge
  have glb := carry_bounded G U hg.2.2.1 (i + 1 + 1) (by omega)
  have hGl1 : carry G (i + 1 + 1) = 1 := by omega
  have hGn9 : G (i + 1) = 9 := by omega
  have gr := backward G U (i + 1) hg (by omega)
  rw [hGb1, hGn9] at gr
  have gb := backCarry_bounded G U (i + 1 + 1) hg.2.2.1
  have grB := quotient_bounds (9 + backCarry G U (i + 1 + 1)) 1 gr
  have hGb2 : backCarry G U (i + 1 + 1) = 1 := by omega
  have bq : carry B (i + 1 + 1) = B (i + 1) / 10 := by
    change (B (i + 1) + carry B (i + 1)) / 10 = B (i + 1) / 10
    rw [hd.source_next_low, Nat.add_zero]
  have bQB := quotient_bounds (B (i + 1)) (carry B (i + 1 + 1)) bq
  have bb := backCarry_bounded B U (i + 1 + 1) hb.2.2.1
  have bn := hb.2.2.1 (i + 1) (by omega)
  have be := nongrowing B G U (i + 1) hb hC.outgoing.source_nongrowing
    hC.outgoing.source_columns (by omega)
  rw [hGn9, hBb0, hd.source_next_low] at be
  have hBn4 : B (i + 1) = 4 := by omega
  have hBl0 : carry B (i + 1 + 1) = 0 := by omega
  have hBb2 : backCarry B U (i + 1 + 1) = 1 := by omega
  have hmA : ∀ k, k < V + 1 → nextColumns A V k = B k := by
    intro k hk
    exact hC.incoming_columns k (by omega)
  have ae := growing A B V (i + 1) ha hC.incoming_growing hmA
    (by omega) hroom
  simp only [Nat.add_sub_cancel] at ae
  rw [hBn4, hs.incoming_back, hA14, hd.incoming_next_low] at ae
  have aq : carry A (i + 1 + 1) = (A (i + 1) + 1) / 10 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = (A (i + 1) + 1) / 10
    rw [hd.incoming_next_low]
  have aqB := quotient_bounds (A (i + 1) + 1) (carry A (i + 1 + 1)) aq
  have ab := backCarry_bounded A V (i + 1) ha.2.2.1
  have al := carry_bounded A V ha.2.2.1 (i + 1 + 1) (by omega)
  have hAn9 : A (i + 1) = 9 := by omega
  have hAl1 : carry A (i + 1 + 1) = 1 := by omega
  have hAb0 : backCarry A V (i + 1) = 0 := by omega
  have ar := backward A V (i + 1) ha hroom
  rw [hAb0, hAn9] at ar
  have ab2 := backCarry_bounded A V (i + 1 + 1) ha.2.2.1
  have arB := quotient_bounds (9 + backCarry A V (i + 1 + 1)) 0 ar
  have hAb2 : backCarry A V (i + 1 + 1) = 0 := by omega
  refine ⟨hAn9, hBn4, hGn9, hAl1, hAb0, hAb2, hBl0, hBb2, hGl1, hGb2,
    ⟨hAl1, hAb2, ?_⟩, ⟨hBl0, hBb2, hGl1, hGb2, ?_⟩⟩
  · simpa only [Nat.add_sub_cancel] using hAn9
  · simpa only [Nat.add_sub_cancel] using hGn9

structure ReverseFirstNormalForm (A B G E : Nat → Nat) (V U m k : Nat) : Prop where
  old_departure : ReverseDeparture A B G E V U m
  old_cut : ReverseNineCut A B G V U m
  digits : ReverseDigitForm A B G E U m
  low_cut : TripleLowCut E (U + 1) m
  successor_lower : E m ≤ E (m + 1) + 1
  reset_cases : 1 ≤ E m → FirstExitResetCases E (U + 1) m
  four_nine_route : E m = 4 ∨ E m = 9 → FirstHighLanguage G E U m k
  zero_return : E m = 0 → E (m + 1) = 0 → ReverseZeroReturn A B G V U m

/-- Every length of the retained zero interval is allowed. Its SAME
later-high index supplies all room needed for the successor and the
first-high language. No unrelated allowed-E predicate is imported. -/
theorem first_reverse_normal_form (A B G E : Nat → Nat) (V U m k : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U m)
    (hd : ReverseDeparture A B G E V U m)
    (hstart : TripleLowCut E (U + 1) 2)
    (hm : 2 ≤ m) (hmk : m < k) (hk : 2 * k < U + 1)
    (hhigh : 10 ≤ E k) (hband : ∀ i, 2 ≤ i → i < m → E i = 0) :
    ReverseFirstNormalForm A B G E V U m k := by
  have hwidth := hC.width
  have hroom : m + 1 < V := by omega
  have idx : 2 + (m - 2) = m := by omega
  have hw := zero_band_low_cuts E (U + 1) 2 (m - 2) hC.final_low
    hstart (by omega) (by
      intro i hi hi'
      exact hband i hi (by omega))
  rw [idx] at hw
  have hne := reverse_exit_ne_six A B G E V U m hC hs hd (by omega) hw.1
  have hform := reverse_digit_form A B G E V U m hd hne
  have hlower := middle_successor_lower G E U m hC.outgoing.middle_admissible
    hC.outgoing.middle_growing hC.outgoing.middle_columns (by omega)
    hs.middle_back hd.middle_next_low hd.middle_balance
  refine ⟨hd, hs, hform, hw.1, hlower, ?_, ?_, ?_⟩
  · intro hlo
    exact (first_exit_reset_cases E (U + 1) m hC.final_low hstart
      hm (by omega) hband hlo hd.emitted_upper).2
  · intro h49
    have hmap : ∀ i, i < U → nextColumns G U i = E i := by
      intro i hi
      exact hC.outgoing.middle_columns i (by omega)
    exact four_nine_first_high_language G E U m k
      hC.outgoing.middle_admissible hC.outgoing.middle_growing hmap
      hC.final_low hm hw.1 h49 hd.middle_balance.symm
      hd.middle_next_low hs.middle_back hmk hk hhigh
  · intro h0 hnext
    exact reverse_zero_return A B G E V U m hC hs hd hroom h0 hnext

#print axioms middle_successor_lower
#print axioms reverse_exit_ne_six
#print axioms reverse_digit_form
#print axioms reverse_zero_return
#print axioms first_reverse_normal_form

end Direct196Nongrowth.KFourUnitFourReverseDepartureCore
