import P196.Direct196Nongrowth.KFourPositiveExitResetCore

/-!
True downstream restriction for a source prefix 1/0/9.
The full original low word and three literal nongrowing rows are retained.
No output-nine premise or following band is assumed.
SOURCE_ONLY_UNCOMPILED; preliminary complete raw domain lemma.
-/
namespace Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveExitResetCore

set_option autoImplicit false
set_option Elab.async false

private theorem row_admissibles (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) :
    Admissible L (row1 q L) ∧ Admissible L (row2 q L) := by
  have hf : Admissible L (row1 q L) := by
    simpa only [nextWidth, hC.source_nongrowing, if_true, row1] using
      NormalizationBridge.admissible_next q L hC.admissible
  have hh : Admissible L (row2 q L) := by
    simpa only [nextWidth, hC.first_nongrowing, if_true, row2] using
      NormalizationBridge.admissible_next (row1 q L) L hf
  exact ⟨hf, hh⟩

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

private theorem low_one_start (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) (hL : 0 < L) (h0 : q 0 = 1) :
    TripleLowCut q L 1 := by
  obtain ⟨haF, _⟩ := row_admissibles q L hC
  have qz : carry q 0 = 0 := rfl
  have ql : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [h0, qz]
  have qb0 : backCarry q L 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hC.source_nongrowing
  have qb1 := backCarry_bounded q L 1 hC.admissible.2.2.1
  have qe := nongrowing q (row1 q L) L 0 hC.admissible
    hC.source_nongrowing (by intro i hi; rfl) hL
  simp only [Nat.reduceAdd] at qe
  have f0 : row1 q L 0 ≤ 3 := by omega
  have fz : carry (row1 q L) 0 = 0 := rfl
  have fl : carry (row1 q L) 1 = 0 := by
    change (row1 q L 0 + carry (row1 q L) 0) / 10 = 0
    rw [fz]
    omega
  have fb0 : backCarry (row1 q L) L 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hC.first_nongrowing
  have fb1 := backCarry_bounded (row1 q L) L 1 haF.2.2.1
  have fe := nongrowing (row1 q L) (row2 q L) L 0 haF
    hC.first_nongrowing (by intro i hi; rfl) hL
  simp only [Nat.reduceAdd] at fe
  have g0 : row2 q L 0 ≤ 7 := by omega
  have gz : carry (row2 q L) 0 = 0 := rfl
  have gl : carry (row2 q L) 1 = 0 := by
    change (row2 q L 0 + carry (row2 q L) 0) / 10 = 0
    rw [gz]
    omega
  exact ⟨ql, fl, gl⟩

private theorem low_nine_continues (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hcut : TripleLowCut q L i) (h9 : q i = 9) :
    row1 q L i = 9 ∧ row2 q L i = 9 ∧
      TripleLowCut q L (i + 1) ∧
      backCarry q L (i + 1) = 1 ∧
      backCarry (row1 q L) L (i + 1) = 1 ∧
      backCarry (row2 q L) L (i + 1) = 1 := by
  obtain ⟨haF, haG⟩ := row_admissibles q L hC
  have qa := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i + 1) haF.2.2.1
  have ga := backCarry_bounded (row2 q L) L (i + 1) haG.2.2.1
  have ql : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [h9, hcut.1]
  have fl : carry (row1 q L) (i + 1) = row1 q L i / 10 := by
    change (row1 q L i + carry (row1 q L) i) / 10 = row1 q L i / 10
    rw [hcut.2.1, Nat.add_zero]
  have gl : carry (row2 q L) (i + 1) = row2 q L i / 10 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = row2 q L i / 10
    rw [hcut.2.2, Nat.add_zero]
  have qr := backward q L i hC.admissible hi
  have fr := backward (row1 q L) L i haF hi
  have gr := backward (row2 q L) L i haG hi
  have qe := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro k hk; rfl) hi
  have fe := nongrowing (row1 q L) (row2 q L) L i haF
    hC.first_nongrowing (by intro k hk; rfl) hi
  have ge := nongrowing (row2 q L) (row3 q L) L i haG
    hC.second_nongrowing (by intro k hk; rfl) hi
  rw [h9] at qr qe
  rw [ql, hcut.1] at qe
  rw [hcut.2.1] at fe
  rw [hcut.2.2] at ge
  have hv := hC.whole_low i hi
  have qback : backCarry q L (i + 1) = 1 := by
    by_cases hz : backCarry q L (i + 1) = 0
    · have q0 : backCarry q L i = 0 := by omega
      have f18 : row1 q L i = 18 := by omega
      have fl1 : carry (row1 q L) (i + 1) = 1 := by omega
      have fb1 : backCarry (row1 q L) L i = 1 := by omega
      have gLo : 16 ≤ row2 q L i := by omega
      have gHi : row2 q L i ≤ 17 := by omega
      have gl1 : carry (row2 q L) (i + 1) = 1 := by omega
      have gb1 : backCarry (row2 q L) L i = 1 := by omega
      omega
    · omega
  have qb1 : backCarry q L i = 1 := by omega
  have f9 : row1 q L i = 9 := by omega
  have fl0 : carry (row1 q L) (i + 1) = 0 := by omega
  have fback : backCarry (row1 q L) L (i + 1) = 1 := by
    by_cases hz : backCarry (row1 q L) L (i + 1) = 0
    · have fb0 : backCarry (row1 q L) L i = 0 := by omega
      have g18 : row2 q L i = 18 := by omega
      have gl1 : carry (row2 q L) (i + 1) = 1 := by omega
      have gb1 : backCarry (row2 q L) L i = 1 := by omega
      omega
    · omega
  have fb1 : backCarry (row1 q L) L i = 1 := by omega
  have g9 : row2 q L i = 9 := by omega
  have gl0 : carry (row2 q L) (i + 1) = 0 := by omega
  have gback : backCarry (row2 q L) L (i + 1) = 1 := by
    by_cases hz : backCarry (row2 q L) L (i + 1) = 0
    · have gb0 : backCarry (row2 q L) L i = 0 := by omega
      omega
    · omega
  exact ⟨f9, g9, ⟨ql, fl0, gl0⟩, qback, fback, gback⟩

private theorem reverse_cut_domain (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hcut : TripleLowCut q L i)
    (hqBack : backCarry q L i = 1)
    (hfBack : backCarry (row1 q L) L i = 1)
    (hgBack : backCarry (row2 q L) L i = 1) :
    q i = 9 ∨ q i = 14 ∨ q i = 17 ∨ q i = 18 := by
  obtain ⟨haF, haG⟩ := row_admissibles q L hC
  have qp := hC.admissible.2.2.1 i hi
  have fp := haF.2.2.1 i hi
  have qa := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have fa := backCarry_bounded (row1 q L) L (i + 1) haF.2.2.1
  have ga := backCarry_bounded (row2 q L) L (i + 1) haG.2.2.1
  have qr := backward q L i hC.admissible hi
  have fr := backward (row1 q L) L i haF hi
  have gr := backward (row2 q L) L i haG hi
  rw [hqBack] at qr
  rw [hfBack] at fr
  rw [hgBack] at gr
  have ql : carry q (i + 1) = q i / 10 := by
    change (q i + carry q i) / 10 = q i / 10
    rw [hcut.1, Nat.add_zero]
  have fl : carry (row1 q L) (i + 1) = row1 q L i / 10 := by
    change (row1 q L i + carry (row1 q L) i) / 10 = row1 q L i / 10
    rw [hcut.2.1, Nat.add_zero]
  have qe := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro k hk; rfl) hi
  have fe := nongrowing (row1 q L) (row2 q L) L i haF
    hC.first_nongrowing (by intro k hk; rfl) hi
  rw [hqBack, hcut.1] at qe
  rw [hfBack, hcut.2.1] at fe
  have qlo : 9 ≤ q i := by omega
  have flo : 9 ≤ row1 q L i := by omega
  have glo : 9 ≤ row2 q L i := by omega
  by_cases h9 : q i = 9
  · exact Or.inl h9
  · have q10 : 10 ≤ q i := by omega
    have ql1 : carry q (i + 1) = 1 := by omega
    have q14 : 14 ≤ q i := by omega
    by_cases h14 : q i = 14
    · exact Or.inr (Or.inl h14)
    · have q15 : 15 ≤ q i := by omega
      have f10 : 10 ≤ row1 q L i := by omega
      have fl1 : carry (row1 q L) (i + 1) = 1 := by omega
      have q17 : 17 ≤ q i := by omega
      exact Or.inr (Or.inr (by omega))

/-- The source-nine cell is not confused with an output-nine premise.
The three actual emitted columns and the full low word first force the
reverse-nine cut; the next source cell then has the displayed domain. -/
theorem low_zero_nine_third_domain (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) (hL : 4 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 0) (h2 : q 2 = 9) :
    row1 q L 2 = 9 ∧ row2 q L 2 = 9 ∧ TripleLowCut q L 3 ∧
      backCarry q L 3 = 1 ∧
      backCarry (row1 q L) L 3 = 1 ∧
      backCarry (row2 q L) L 3 = 1 ∧
      (q 3 = 9 ∨ q 3 = 14 ∨ q 3 = 17 ∨ q 3 = 18) := by
  have hstart := low_one_start q L hC (by omega) h0
  have hwalk := zero_band_low_cuts q L 1 1 hC hstart (by omega) (by
    intro i hi hi'
    have heq : i = 1 := by omega
    simpa only [heq] using h1)
  have hcut2 : TripleLowCut q L 2 := by
    simpa only [Nat.reduceAdd] using hwalk.1
  have hnext := low_nine_continues q L 2 hC (by omega) hcut2 h2
  have hnext3 :
      row1 q L 2 = 9 ∧ row2 q L 2 = 9 ∧ TripleLowCut q L 3 ∧
        backCarry q L 3 = 1 ∧
        backCarry (row1 q L) L 3 = 1 ∧
        backCarry (row2 q L) L 3 = 1 := by
    simpa only [Nat.reduceAdd] using hnext
  rcases hnext3 with ⟨hf, hg, hc, hq, hfb, hgb⟩
  have hdomain := reverse_cut_domain q L 3 hC (by omega) hc hq hfb hgb
  exact ⟨hf, hg, hc, hq, hfb, hgb, hdomain⟩

#print axioms low_zero_nine_third_domain

end Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore
