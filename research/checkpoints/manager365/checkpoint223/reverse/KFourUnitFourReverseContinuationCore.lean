import P196.Direct196Nongrowth.KFourUnitFourReverseDepartureCore

/-! Whole-word successor restrictions and the coupled reverse-eight
obstruction. This source is additive and SOURCE_ONLY_UNCOMPILED.
All low/reflected quantities are actual carries of the SAME words. -/
namespace Direct196Nongrowth.KFourUnitFourReverseContinuationCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourPositiveSmallExitCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

set_option autoImplicit false
set_option Elab.async false

private theorem admissible_rows (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) :
    Admissible L (row1 q L) ∧ Admissible L (row2 q L) := by
  have hf : Admissible L (row1 q L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next q L hC.admissible
  have hh : Admissible L (row2 q L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L hf
  exact ⟨hf, hh⟩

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

private theorem nongrowing (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hz : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have h := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  have idx : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, idx] using h

/-- At a low-cut eight the retained three-step final-low condition
bounds the next coefficient by fourteen. No next bound is assumed. -/
theorem eight_successor_le_fourteen (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hs : TripleLowCut q L i) (h8 : q i = 8) :
    q (i + 1) ≤ 14 := by
  by_cases hle : q (i + 1) ≤ 14
  · exact hle
  · have h15 : 15 ≤ q (i + 1) := by omega
    obtain ⟨hf, hh⟩ := admissible_rows q L hC
    have qb2 := backCarry_bounded q L (i + 1 + 1) hC.admissible.2.2.1
    have qr1 := backward q L (i + 1) hC.admissible hroom
    have qr1B := quotient_bounds (q (i + 1) + backCarry q L (i + 1 + 1))
      (backCarry q L (i + 1)) qr1
    have qb1 := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
    have hqb1 : backCarry q L (i + 1) = 1 := by omega
    have qr0 := backward q L i hC.admissible (by omega)
    have hqb0 : backCarry q L i = 0 := by
      simpa only [h8, hqb1, Nat.reduceAdd, Nat.reduceDiv] using qr0
    have hql0 : carry q (i + 1) = 0 := by
      change (q i + carry q i) / 10 = 0
      simp only [h8, hs.1, Nat.reduceAdd, Nat.reduceDiv]
    have qc : row1 q L i + 10 * (carry q (i + 1) + backCarry q L i) =
        2 * q i + carry q i + backCarry q L (i + 1) :=
      nongrowing q L i hC.admissible (by omega) hC.source_nongrowing
    rw [hql0, hqb0, h8, hs.1, hqb1] at qc
    have hf17 : row1 q L i = 17 := by omega
    have hfl1 : carry (row1 q L) (i + 1) = 1 := by
      change (row1 q L i + carry (row1 q L) i) / 10 = 1
      simp only [hf17, hs.2.1, Nat.reduceAdd, Nat.reduceDiv]
    have fb1 := backCarry_bounded (row1 q L) L (i + 1) hf.2.2.1
    have fr0 := backward (row1 q L) L i hf (by omega)
    rw [hf17] at fr0
    have fr0B := quotient_bounds (17 + backCarry (row1 q L) L (i + 1))
      (backCarry (row1 q L) L i) fr0
    have hfb0 : backCarry (row1 q L) L i = 1 := by omega
    have fc : row2 q L i +
        10 * (carry (row1 q L) (i + 1) + backCarry (row1 q L) L i) =
        2 * row1 q L i + carry (row1 q L) i +
          backCarry (row1 q L) L (i + 1) :=
      nongrowing (row1 q L) L i hf (by omega) hC.first_nongrowing
    rw [hfl1, hfb0, hf17, hs.2.1] at fc
    have hhval : row2 q L i = 14 + backCarry (row1 q L) L (i + 1) := by omega
    have hhl1 : carry (row2 q L) (i + 1) = 1 := by
      change (row2 q L i + carry (row2 q L) i) / 10 = 1
      rw [hs.2.2, Nat.add_zero]
      have he := Nat.mod_add_div (row2 q L i) 10
      have hm := Nat.mod_lt (row2 q L i) (by decide : 0 < 10)
      omega
    have hb1 := backCarry_bounded (row2 q L) L (i + 1) hh.2.2.1
    have hr0 := backward (row2 q L) L i hh (by omega)
    have hr0B := quotient_bounds (row2 q L i + backCarry (row2 q L) L (i + 1))
      (backCarry (row2 q L) L i) hr0
    have hhb0 : backCarry (row2 q L) L i = 1 := by omega
    have hc : row3 q L i +
        10 * (carry (row2 q L) (i + 1) + backCarry (row2 q L) L i) =
        2 * row2 q L i + carry (row2 q L) i +
          backCarry (row2 q L) L (i + 1) :=
      nongrowing (row2 q L) L i hh (by omega) hC.second_nongrowing
    rw [hhl1, hhb0, hs.2.2] at hc
    have hd := hC.whole_low i (by omega)
    have hfb1 : backCarry (row1 q L) L (i + 1) = 0 := by omega
    have qn := hC.admissible.2.2.1 (i + 1) hroom
    have hql1 : carry q (i + 1 + 1) = 1 := by
      change (q (i + 1) + carry q (i + 1)) / 10 = 1
      rw [hql0, Nat.add_zero]
      have he := Nat.mod_add_div (q (i + 1)) 10
      have hm := Nat.mod_lt (q (i + 1)) (by decide : 0 < 10)
      omega
    have qc1 : row1 q L (i + 1) +
        10 * (carry q (i + 1 + 1) + backCarry q L (i + 1)) =
        2 * q (i + 1) + carry q (i + 1) +
          backCarry q L (i + 1 + 1) :=
      nongrowing q L (i + 1) hC.admissible hroom hC.source_nongrowing
    rw [hql1, hqb1, hql0] at qc1
    have hf10 : 10 ≤ row1 q L (i + 1) := by omega
    have fr1 := backward (row1 q L) L (i + 1) hf hroom
    rw [hfb1] at fr1
    have fr1B := quotient_bounds
      (row1 q L (i + 1) + backCarry (row1 q L) L (i + 1 + 1)) 0 fr1
    omega

/-- A low-cut seven cannot have a smaller successor under the SAME
whole final-low word. The next coefficient is not selected beforehand. -/
theorem seven_successor_at_least_seven (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hroom : i + 1 < L)
    (hs : TripleLowCut q L i) (h7 : q i = 7) :
    7 ≤ q (i + 1) := by
  by_cases hge : 7 ≤ q (i + 1)
  · exact hge
  · have h6 : q (i + 1) ≤ 6 := by omega
    obtain ⟨hf, hh⟩ := admissible_rows q L hC
    have qb2 := backCarry_bounded q L (i + 1 + 1) hC.admissible.2.2.1
    have qr1 := backward q L (i + 1) hC.admissible hroom
    have qr1B := quotient_bounds (q (i + 1) + backCarry q L (i + 1 + 1))
      (backCarry q L (i + 1)) qr1
    have hqb1 : backCarry q L (i + 1) = 0 := by omega
    have qr0 := backward q L i hC.admissible (by omega)
    have hqb0 : backCarry q L i = 0 := by
      simpa only [h7, hqb1, Nat.reduceAdd, Nat.reduceDiv] using qr0
    have hql0 : carry q (i + 1) = 0 := by
      change (q i + carry q i) / 10 = 0
      simp only [h7, hs.1, Nat.reduceAdd, Nat.reduceDiv]
    have qc : row1 q L i + 10 * (carry q (i + 1) + backCarry q L i) =
        2 * q i + carry q i + backCarry q L (i + 1) :=
      nongrowing q L i hC.admissible (by omega) hC.source_nongrowing
    rw [hql0, hqb0, h7, hs.1, hqb1] at qc
    have hf14 : row1 q L i = 14 := by omega
    have hfl1 : carry (row1 q L) (i + 1) = 1 := by
      change (row1 q L i + carry (row1 q L) i) / 10 = 1
      simp only [hf14, hs.2.1, Nat.reduceAdd, Nat.reduceDiv]
    have fb1 := backCarry_bounded (row1 q L) L (i + 1) hf.2.2.1
    have fr0 := backward (row1 q L) L i hf (by omega)
    rw [hf14] at fr0
    have fr0B := quotient_bounds (14 + backCarry (row1 q L) L (i + 1))
      (backCarry (row1 q L) L i) fr0
    have hfb0 : backCarry (row1 q L) L i = 1 := by omega
    have fc : row2 q L i +
        10 * (carry (row1 q L) (i + 1) + backCarry (row1 q L) L i) =
        2 * row1 q L i + carry (row1 q L) i +
          backCarry (row1 q L) L (i + 1) :=
      nongrowing (row1 q L) L i hf (by omega) hC.first_nongrowing
    rw [hfl1, hfb0, hf14, hs.2.1] at fc
    have hhval : row2 q L i = 8 + backCarry (row1 q L) L (i + 1) := by omega
    have hhl0 : carry (row2 q L) (i + 1) = 0 := by
      change (row2 q L i + carry (row2 q L) i) / 10 = 0
      rw [hs.2.2, Nat.add_zero]
      exact Nat.div_eq_of_lt (by omega)
    have hb1 := backCarry_bounded (row2 q L) L (i + 1) hh.2.2.1
    have hr0 := backward (row2 q L) L i hh (by omega)
    have hr0B := quotient_bounds (row2 q L i + backCarry (row2 q L) L (i + 1))
      (backCarry (row2 q L) L i) hr0
    have hc : row3 q L i +
        10 * (carry (row2 q L) (i + 1) + backCarry (row2 q L) L i) =
        2 * row2 q L i + carry (row2 q L) i +
          backCarry (row2 q L) L (i + 1) :=
      nongrowing (row2 q L) L i hh (by omega) hC.second_nongrowing
    rw [hhl0, hs.2.2] at hc
    have hd := hC.whole_low i (by omega)
    have hfb1 : backCarry (row1 q L) L (i + 1) = 1 := by omega
    have hhb1 : backCarry (row2 q L) L (i + 1) = 1 := by omega
    have hql1 : carry q (i + 1 + 1) = 0 := by
      change (q (i + 1) + carry q (i + 1)) / 10 = 0
      rw [hql0, Nat.add_zero]
      exact Nat.div_eq_of_lt (by omega)
    have qc1 : row1 q L (i + 1) +
        10 * (carry q (i + 1 + 1) + backCarry q L (i + 1)) =
        2 * q (i + 1) + carry q (i + 1) +
          backCarry q L (i + 1 + 1) :=
      nongrowing q L (i + 1) hC.admissible hroom hC.source_nongrowing
    rw [hql1, hqb1, hql0] at qc1
    have hf13 : row1 q L (i + 1) ≤ 13 := by omega
    have fb2 := backCarry_bounded (row1 q L) L (i + 1 + 1) hf.2.2.1
    have fr1 := backward (row1 q L) L (i + 1) hf hroom
    rw [hfb1] at fr1
    have fr1B := quotient_bounds
      (row1 q L (i + 1) + backCarry (row1 q L) L (i + 1 + 1)) 1 fr1
    have hf9 : 9 ≤ row1 q L (i + 1) := by omega
    have hfl2 : carry (row1 q L) (i + 1 + 1) = 1 := by
      change (row1 q L (i + 1) + carry (row1 q L) (i + 1)) / 10 = 1
      rw [hfl1]
      have he := Nat.mod_add_div (row1 q L (i + 1) + 1) 10
      have hm := Nat.mod_lt (row1 q L (i + 1) + 1) (by decide : 0 < 10)
      omega
    have fc1 : row2 q L (i + 1) +
        10 * (carry (row1 q L) (i + 1 + 1) + backCarry (row1 q L) L (i + 1)) =
        2 * row1 q L (i + 1) + carry (row1 q L) (i + 1) +
          backCarry (row1 q L) L (i + 1 + 1) :=
      nongrowing (row1 q L) L (i + 1) hf hroom hC.first_nongrowing
    rw [hfl2, hfb1, hfl1] at fc1
    have hh8 : row2 q L (i + 1) ≤ 8 := by omega
    have hb2 := backCarry_bounded (row2 q L) L (i + 1 + 1) hh.2.2.1
    have hr1 := backward (row2 q L) L (i + 1) hh hroom
    rw [hhb1] at hr1
    have hr1B := quotient_bounds
      (row2 q L (i + 1) + backCarry (row2 q L) L (i + 1 + 1)) 1 hr1
    omega

/-- Uniform exact remainder balance at the next incoming cell.
Both possible reflected orientations of an incoming source nine remain. -/
theorem reverse_following_incoming (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) :
    B (i + 1) + 10 =
      A i + (A (i + 1) + 1) % 10 + backCarry A V (i + 1) ∧
    A i ≤ B (i + 1) + 10 ∧ B (i + 1) ≤ A i := by
  have hwidth := hC.width
  have ha := hC.incoming_admissible
  have he := next_column_overflow_interior A V (i + 1) (by omega)
    hroom ha.2.2.2.1 hC.incoming_growing
  rw [hC.incoming_columns (i + 1) (by omega)] at he
  have ip : V - (i + 1) + 1 = V - i := by omega
  rw [ip] at he
  have he' : B (i + 1) +
      10 * (carry A (i + 1 + 1) + backCarry A V i) =
      A (i + 1) + A i + carry A (i + 1) + backCarry A V (i + 1) := by
    simpa only [backCarry, Nat.add_sub_cancel] using he
  rw [hs.incoming_back, hd.incoming_next_low] at he'
  have hq : carry A (i + 1 + 1) = (A (i + 1) + 1) / 10 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = (A (i + 1) + 1) / 10
    rw [hd.incoming_next_low]
  have hdiv := Nat.mod_add_div (A (i + 1) + 1) 10
  rw [← hq] at hdiv
  have hmod := Nat.mod_lt (A (i + 1) + 1) (by decide : 0 < 10)
  have hbit := backCarry_bounded A V (i + 1) ha.2.2.1
  exact ⟨by omega, by omega, by omega⟩

/-- A reverse emitted eight would force a next E coefficient at least
fifteen. The same whole final-low word bounds it by fourteen. -/
theorem reverse_exit_ne_eight (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) (hcut : TripleLowCut E (U + 1) i) :
    E i ≠ 8 := by
  intro h8
  have hwidth := hC.width
  have hb := hC.outgoing.source_admissible
  have hg := hC.outgoing.middle_admissible
  have he := hd.emitted_balance
  have hbit := hd.source_next_back_bit
  have hG := hd.middle_balance
  have hA18 : A i = 18 := by
    have ha := hd.incoming_upper
    omega
  have hBb0 : backCarry B U (i + 1) = 0 := by omega
  have hG17 : G i = 17 := by omega
  have hinterval := reverse_following_incoming A B G E V U i hC hs hd hroom
  have hB8 : 8 ≤ B (i + 1) := by have h := hinterval.2.1; omega
  have bb2 := backCarry_bounded B U (i + 1 + 1) hb.2.2.1
  have br1 := backward B U (i + 1) hb (by omega)
  rw [hBb0] at br1
  have br1B := quotient_bounds (B (i + 1) + backCarry B U (i + 1 + 1)) 0 br1
  have hB9 : B (i + 1) ≤ 9 := by omega
  have hBl0 : carry B (i + 1 + 1) = 0 := by
    change (B (i + 1) + carry B (i + 1)) / 10 = 0
    rw [hd.source_next_low, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have be := next_column_no_overflow B U (i + 1) (by omega)
    hb.2.2.2.1 hC.outgoing.source_nongrowing
  have bi : U - 1 - (i + 1) = U - (i + 1 + 1) := by omega
  have be' : G (i + 1) +
      10 * (carry B (i + 1 + 1) + backCarry B U (i + 1)) =
      2 * B (i + 1) + carry B (i + 1) + backCarry B U (i + 1 + 1) := by
    simpa only [hC.outgoing.source_columns (i + 1) (by omega), backCarry, bi] using be
  rw [hBl0, hBb0, hd.source_next_low] at be'
  have hG16 : 16 ≤ G (i + 1) := by omega
  have gnb := hg.2.2.1 (i + 1) (by omega)
  have hGl1 : carry G (i + 1 + 1) = 1 := by
    change (G (i + 1) + carry G (i + 1)) / 10 = 1
    rw [hd.middle_next_low]
    have heq := Nat.mod_add_div (G (i + 1) + 1) 10
    have hmod := Nat.mod_lt (G (i + 1) + 1) (by decide : 0 < 10)
    omega
  have gb2 := backCarry_bounded G U (i + 1 + 1) hg.2.2.1
  have gr1 := backward G U (i + 1) hg (by omega)
  have gr1B := quotient_bounds (G (i + 1) + backCarry G U (i + 1 + 1))
    (backCarry G U (i + 1)) gr1
  have hGb1 : backCarry G U (i + 1) = 1 := by omega
  have ge := next_column_overflow_interior G U (i + 1) (by omega)
    (by omega) hg.2.2.2.1 hC.outgoing.middle_growing
  have gi : U - (i + 1) + 1 = U - i := by omega
  have ge' : E (i + 1) +
      10 * (carry G (i + 1 + 1) + backCarry G U i) =
      G (i + 1) + G i + carry G (i + 1) + backCarry G U (i + 1) := by
    simpa only [hC.outgoing.middle_columns (i + 1) (by omega),
      Nat.add_sub_cancel, backCarry, gi] using ge
  rw [hGl1, hs.middle_back, hG17, hd.middle_next_low, hGb1] at ge'
  have hE15 : 15 ≤ E (i + 1) := by omega
  have hE14 := eight_successor_le_fourteen E (U + 1) i hC.final_low
    (by omega) hcut h8
  omega

structure ReverseFourFollowing (A B G E : Nat → Nat) (V U i : Nat) : Prop where
  incoming_current : A i = 16
  source_current : B i = 6
  source_back_next : backCarry B U (i + 1) = 0
  middle_current : G i = 13
  output_next : E (i + 1) = 9
  source_next : B (i + 1) = 7
  source_low_after : carry B (i + 1 + 1) = 0
  source_back_after : backCarry B U (i + 1 + 1) = 0
  middle_next : G (i + 1) = 14
  middle_low_after : carry G (i + 1 + 1) = 1
  middle_back_next : backCarry G U (i + 1) = 1
  incoming_cases :
    (A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
    (A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 1 ∧
      backCarry A V (i + 1) = 1 ∧ backCarry A V (i + 1 + 1) = 1)
  output_cut_after : TripleNineCut E (U + 1) (i + 1 + 1)

/-- The reverse emitted-four branch has a different exact following
cell from the ordinary emitted-four branch. Its source-nine wrap keeps
the genuine incoming low carry one. -/
theorem reverse_four_following (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hs : ReverseNineCut A B G V U i)
    (hd : ReverseDeparture A B G E V U i)
    (hroom : i + 1 < V) (hcut : TripleLowCut E (U + 1) i)
    (h4 : E i = 4) :
    ReverseFourFollowing A B G E V U i := by
  have hwidth := hC.width
  have ha := hC.incoming_admissible
  have hb := hC.outgoing.source_admissible
  have hg := hC.outgoing.middle_admissible
  have he := hd.emitted_balance
  have hbit := hd.source_next_back_bit
  have hrel := hd.source_relation
  have hmid := hd.middle_balance
  have hA16 : A i = 16 := by omega
  have hB6 : B i = 6 := by omega
  have hBb0 : backCarry B U (i + 1) = 0 := by omega
  have hG13 : G i = 13 := by omega
  have hinterval := reverse_following_incoming A B G E V U i hC hs hd hroom
  have hBnext6 : 6 ≤ B (i + 1) := by have h := hinterval.2.1; omega
  have bb2 := backCarry_bounded B U (i + 1 + 1) hb.2.2.1
  have br1 := backward B U (i + 1) hb (by omega)
  rw [hBb0] at br1
  have br1B := quotient_bounds (B (i + 1) + backCarry B U (i + 1 + 1)) 0 br1
  have hBnext9 : B (i + 1) ≤ 9 := by omega
  have hBl0 : carry B (i + 1 + 1) = 0 := by
    change (B (i + 1) + carry B (i + 1)) / 10 = 0
    rw [hd.source_next_low, Nat.add_zero]
    exact Nat.div_eq_of_lt (by omega)
  have be := next_column_no_overflow B U (i + 1) (by omega)
    hb.2.2.2.1 hC.outgoing.source_nongrowing
  have bi : U - 1 - (i + 1) = U - (i + 1 + 1) := by omega
  have be' : G (i + 1) +
      10 * (carry B (i + 1 + 1) + backCarry B U (i + 1)) =
      2 * B (i + 1) + carry B (i + 1) + backCarry B U (i + 1 + 1) := by
    simpa only [hC.outgoing.source_columns (i + 1) (by omega), backCarry, bi] using be
  rw [hBl0, hBb0, hd.source_next_low] at be'
  have hG12 : 12 ≤ G (i + 1) := by omega
  have gnb := hg.2.2.1 (i + 1) (by omega)
  have hGl1 : carry G (i + 1 + 1) = 1 := by
    change (G (i + 1) + carry G (i + 1)) / 10 = 1
    rw [hd.middle_next_low]
    have heq := Nat.mod_add_div (G (i + 1) + 1) 10
    have hmod := Nat.mod_lt (G (i + 1) + 1) (by decide : 0 < 10)
    omega
  have gb2 := backCarry_bounded G U (i + 1 + 1) hg.2.2.1
  have gr1 := backward G U (i + 1) hg (by omega)
  have gr1B := quotient_bounds (G (i + 1) + backCarry G U (i + 1 + 1))
    (backCarry G U (i + 1)) gr1
  have hGb1 : backCarry G U (i + 1) = 1 := by omega
  have ge := next_column_overflow_interior G U (i + 1) (by omega)
    (by omega) hg.2.2.2.1 hC.outgoing.middle_growing
  have gi : U - (i + 1) + 1 = U - i := by omega
  have ge' : E (i + 1) +
      10 * (carry G (i + 1 + 1) + backCarry G U i) =
      G (i + 1) + G i + carry G (i + 1) + backCarry G U (i + 1) := by
    simpa only [hC.outgoing.middle_columns (i + 1) (by omega),
      Nat.add_sub_cancel, backCarry, gi] using ge
  rw [hGl1, hs.middle_back, hG13, hd.middle_next_low, hGb1] at ge'
  have hE13 : E (i + 1) ≤ 13 := by omega
  have htail := (four_or_nine_enters_tail E (U + 1) i hC.final_low
    (by omega) hcut (Or.inl h4)).1
  have hE9 : E (i + 1) = 9 := by
    by_cases h9 : E (i + 1) = 9
    · exact h9
    · have hh := triple_nine_high_exit E (U + 1) (i + 1)
        hC.final_low (by omega) htail h9
      rcases hh with h | h | h | h
      all_goals have hvalue := h.1; omega
  have hafter := (four_or_nine_enters_tail E (U + 1) (i + 1)
    hC.final_low (by omega) htail.1 (Or.inr hE9)).1
  have hG14 : G (i + 1) = 14 := by omega
  have hB7 : B (i + 1) = 7 := by omega
  have hBb2 : backCarry B U (i + 1 + 1) = 0 := by omega
  have ae := next_column_overflow_interior A V (i + 1) (by omega)
    hroom ha.2.2.2.1 hC.incoming_growing
  rw [hC.incoming_columns (i + 1) (by omega)] at ae
  have ai : V - (i + 1) + 1 = V - i := by omega
  rw [ai] at ae
  have ae' : B (i + 1) +
      10 * (carry A (i + 1 + 1) + backCarry A V i) =
      A (i + 1) + A i + carry A (i + 1) + backCarry A V (i + 1) := by
    simpa only [backCarry, Nat.add_sub_cancel] using ae
  rw [hB7, hs.incoming_back, hA16, hd.incoming_next_low] at ae'
  have aq : carry A (i + 1 + 1) = (A (i + 1) + 1) / 10 := by
    change (A (i + 1) + carry A (i + 1)) / 10 = (A (i + 1) + 1) / 10
    rw [hd.incoming_next_low]
  have aqB := quotient_bounds (A (i + 1) + 1) (carry A (i + 1 + 1)) aq
  have alB := carry_bounded A V ha.2.2.1 (i + 1 + 1) (by omega)
  have ab1 := backCarry_bounded A V (i + 1) ha.2.2.1
  have ab2 := backCarry_bounded A V (i + 1 + 1) ha.2.2.1
  have ar := backward A V (i + 1) ha hroom
  have arB := quotient_bounds (A (i + 1) + backCarry A V (i + 1 + 1))
    (backCarry A V (i + 1)) ar
  have hAcases :
      (A (i + 1) = 0 ∧ carry A (i + 1 + 1) = 0 ∧ backCarry A V (i + 1) = 0) ∨
      (A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 1 ∧
        backCarry A V (i + 1) = 1 ∧ backCarry A V (i + 1 + 1) = 1) := by
    by_cases hl0 : carry A (i + 1 + 1) = 0
    · exact Or.inl ⟨by omega, hl0, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩
  exact ⟨hA16, hB6, hBb0, hG13, hE9, hB7, hBl0, hBb2, hG14, hGl1,
    hGb1, hAcases, hafter⟩

def ReverseContinuationForm (A B G E : Nat → Nat) (V U m k : Nat) : Prop :=
  ReverseFirstNormalForm A B G E V U m k ∧
  E m ≠ 8 ∧
  (E m = 7 → 7 ≤ E (m + 1)) ∧
  (E m = 4 → ReverseFourFollowing A B G E V U m)

/-- Strengthen one supplied normal-form record; no new m, k, row or
first-exit selection is made. The original nine-case record is retained. -/
theorem refine_reverse_continuation (A B G E : Nat → Nat) (V U m k : Nat)
    (hC : CoupledRows A B G E V U)
    (hN : ReverseFirstNormalForm A B G E V U m k)
    (hm : 2 ≤ m) (hmk : m < k) (hk : 2 * k < U + 1) :
    ReverseContinuationForm A B G E V U m k := by
  have hwidth := hC.width
  have hroom : m + 1 < V := by omega
  refine ⟨hN, reverse_exit_ne_eight A B G E V U m hC hN.old_cut
    hN.old_departure hroom hN.low_cut, ?_, ?_⟩
  · intro h7
    exact seven_successor_at_least_seven E (U + 1) m hC.final_low
      (by omega) hN.low_cut h7
  · intro h4
    exact reverse_four_following A B G E V U m hC hN.old_cut
      hN.old_departure hroom hN.low_cut h4

#print axioms eight_successor_le_fourteen
#print axioms seven_successor_at_least_seven
#print axioms reverse_following_incoming
#print axioms reverse_exit_ne_eight

#print axioms reverse_four_following
#print axioms refine_reverse_continuation

end Direct196Nongrowth.KFourUnitFourReverseContinuationCore
