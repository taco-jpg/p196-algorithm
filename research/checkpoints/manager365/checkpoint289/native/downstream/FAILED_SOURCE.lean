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

private theorem growing (q r : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hm : ∀ k, k < L + 1 → nextColumns q L k = r k)
    (hi0 : 0 < i) (hi : i < L) :
    r i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have h := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have idx : L - (i - 1) = L - i + 1 := by omega
  simpa only [hm i (by omega), backCarry, idx] using h

/-- The SAME B/G/E rows retain both E1/E2 alternatives. The zero/9 arm
uses every actual low row; it does not assume that a source-nine cell
already emits nine. The excluded fourth coefficients are only 10 and 11. -/
theorem five_four_nine_fourth_restriction
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9) :
    G 1 = 9 ∧ G 2 = 9 ∧ carry B 3 = 0 ∧ backCarry B U 3 = 1 ∧
      9 ≤ B 3 ∧ G 3 ≤ 17 ∧ E 1 = backCarry G U 3 ∧
      E 3 + 10 * carry G 4 + 9 * E 1 = G 3 + 10 ∧
      (B 3 = 9 ∨ 12 ≤ B 3) ∧
      ((E 1 = 0 ∧ E 2 = 9 ∧
          row1 E (U + 1) 2 = 9 ∧ row2 E (U + 1) 2 = 9 ∧
          row3 E (U + 1) 2 = 9 ∧ TripleLowCut E (U + 1) 3 ∧
          backCarry E (U + 1) 3 = 1 ∧
          backCarry (row1 E (U + 1)) (U + 1) 3 = 1 ∧
          backCarry (row2 E (U + 1)) (U + 1) 3 = 1 ∧
          (E 3 = 9 ∨ E 3 = 14 ∨ E 3 = 17 ∨ E 3 = 18)) ∨
       (E 1 = 1 ∧ E 2 = 0 ∧ E 3 ≤ 8)) := by
  have bz : carry B 0 = 0 := rfl
  have bl1 : carry B 1 = 0 := by
    change (B 0 + carry B 0) / 10 = 0
    rw [h0, bz]
  have bl2 : carry B 2 = 0 := by
    change (B 1 + carry B 1) / 10 = 0
    rw [h1, bl1]
  have bl3 : carry B 3 = 0 := by
    change (B 2 + carry B 2) / 10 = 0
    rw [h2, bl2]
  have bb0 : backCarry B U 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hNG
  have bb1 := backCarry_bounded B U 1 hB.2.2.1
  have bb2 := backCarry_bounded B U 2 hB.2.2.1
  have bb3 := backCarry_bounded B U 3 hB.2.2.1
  have bb4 := backCarry_bounded B U 4 hB.2.2.1
  have b0eq := nongrowing B G U 0 hB hNG hBG (by omega)
  have b1eq := nongrowing B G U 1 hB hNG hBG (by omega)
  have b2eq := nongrowing B G U 2 hB hNG hBG (by omega)
  have b3eq := nongrowing B G U 3 hB hNG hBG (by omega)
  simp only [Nat.reduceAdd] at b0eq b1eq b2eq b3eq
  have br2 := backward B U 2 hB (by omega)
  have br3 := backward B U 3 hB (by omega)
  simp only [Nat.reduceAdd] at br2 br3
  have bbOne : backCarry B U 1 = 0 := by omega
  have gOne : G 1 = 9 := by
    rcases hGsecond with h | h | h | h | h | h <;> omega
  have bbTwo : backCarry B U 2 = 1 := by omega
  have bbThree : backCarry B U 3 = 1 := by omega
  have gTwo : G 2 = 9 := by omega
  have b3Bound := hB.2.2.1 3 (by omega)
  have bl4 : carry B 4 = B 3 / 10 := by
    change (B 3 + carry B 3) / 10 = B 3 / 10
    rw [bl3, Nat.add_zero]
  have b3Low : 9 ≤ B 3 := by omega
  have g3Bound : G 3 ≤ 17 := by
    by_cases hNine : B 3 = 9
    · have blZero : carry B 4 = 0 := by omega
      have bbFour : backCarry B U 4 = 1 := by omega
      omega
    · have bTen : 10 ≤ B 3 := by omega
      have blOne : carry B 4 = 1 := by omega
      omega
  have gz : carry G 0 = 0 := rfl
  have gl1 : carry G 1 = 1 := by
    change (G 0 + carry G 0) / 10 = 1
    rw [hG0, gz]
  have gl2 : carry G 2 = 1 := by
    change (G 1 + carry G 1) / 10 = 1
    rw [gOne, gl1]
  have gl3 : carry G 3 = 1 := by
    change (G 2 + carry G 2) / 10 = 1
    rw [gTwo, gl2]
  have gl4 : carry G 4 = (G 3 + 1) / 10 := by
    change (G 3 + carry G 3) / 10 = (G 3 + 1) / 10
    rw [gl3]
  have gb0 : backCarry G U 0 = 1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have gb1 := backCarry_bounded G U 1 hG.2.2.1
  have gb2 := backCarry_bounded G U 2 hG.2.2.1
  have gb3 := backCarry_bounded G U 3 hG.2.2.1
  have gb4 := backCarry_bounded G U 4 hG.2.2.1
  have gr1 := backward G U 1 hG (by omega)
  have gr2 := backward G U 2 hG (by omega)
  have gr3 := backward G U 3 hG (by omega)
  simp only [Nat.reduceAdd] at gr1 gr2 gr3
  have gBack12 : backCarry G U 1 = backCarry G U 2 := by omega
  have gBack23 : backCarry G U 2 = backCarry G U 3 := by omega
  have e1eq := growing G E U 1 hG hGrow hGE (by omega) (by omega)
  have e2eq := growing G E U 2 hG hGrow hGE (by omega) (by omega)
  have e3eq := growing G E U 3 hG hGrow hGE (by omega) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at e1eq e2eq e3eq
  have eOne : E 1 = backCarry G U 3 := by omega
  have eTwo : E 2 + 9 * backCarry G U 3 = 9 := by omega
  have eThree : E 3 + 10 * carry G 4 + 9 * E 1 = G 3 + 10 := by omega
  have eCases :
      ((E 1 = 0 ∧ E 2 = 9 ∧
          row1 E (U + 1) 2 = 9 ∧ row2 E (U + 1) 2 = 9 ∧
          row3 E (U + 1) 2 = 9 ∧ TripleLowCut E (U + 1) 3 ∧
          backCarry E (U + 1) 3 = 1 ∧
          backCarry (row1 E (U + 1)) (U + 1) 3 = 1 ∧
          backCarry (row2 E (U + 1)) (U + 1) 3 = 1 ∧
          (E 3 = 9 ∨ E 3 = 14 ∨ E 3 = 17 ∨ E 3 = 18)) ∨
       (E 1 = 1 ∧ E 2 = 0 ∧ E 3 ≤ 8)) := by
    by_cases hZero : backCarry G U 3 = 0
    · have eOneZero : E 1 = 0 := by omega
      have eTwoNine : E 2 = 9 := by omega
      have hd := low_zero_nine_third_domain E (U + 1) hC
        (by omega) hE0 eOneZero eTwoNine
      rcases hd with ⟨hf, hh, hcut, heback, hfback, hhback, hdomain⟩
      obtain ⟨_, haH⟩ := row_admissibles E (U + 1) hC
      have hrec : carry (row2 E (U + 1)) 3 =
          (row2 E (U + 1) 2 + carry (row2 E (U + 1)) 2) / 10 := rfl
      have hlow2 : carry (row2 E (U + 1)) 2 = 0 := by
        rw [hcut.2.2, hh] at hrec
        omega
      have hback2 := backward (row2 E (U + 1)) (U + 1) 2 haH (by omega)
      simp only [Nat.reduceAdd] at hback2
      rw [hh, hhback] at hback2
      have hbackTwo : backCarry (row2 E (U + 1)) (U + 1) 2 = 1 := by
        omega
      have heq := nongrowing (row2 E (U + 1)) (row3 E (U + 1))
        (U + 1) 2 haH hC.second_nongrowing (by intro i hi; rfl) (by omega)
      simp only [Nat.reduceAdd] at heq
      rw [hcut.2.2, hbackTwo, hh, hlow2, hhback] at heq
      have hthird : row3 E (U + 1) 2 = 9 := by omega
      exact Or.inl ⟨eOneZero, eTwoNine, hf, hh, hthird, hcut,
        heback, hfback, hhback, hdomain⟩
    · have hOne : backCarry G U 3 = 1 := by omega
      have gNine : 9 ≤ G 3 := by omega
      have gCarry : carry G 4 = 1 := by omega
      exact Or.inr ⟨by omega, by omega, by omega⟩
  have bDomain : B 3 = 9 ∨ 12 ≤ B 3 := by
    by_cases hNine : B 3 = 9
    · exact Or.inl hNine
    · by_cases hTwelve : 12 ≤ B 3
      · exact Or.inr hTwelve
      · have bTen : 10 ≤ B 3 := by omega
        have bEleven : B 3 ≤ 11 := by omega
        have bCarry : carry B 4 = 1 := by omega
        have gThree : G 3 ≤ 3 := by omega
        have gBack : backCarry G U 3 = 0 := by omega
        have gCarry : carry G 4 = 0 := by omega
        have eLo : 10 ≤ E 3 := by omega
        have eHi : E 3 ≤ 13 := by omega
        rcases eCases with hZero | hOne
        · rcases hZero.2.2.2.2.2.2.2.2.2 with h | h | h | h <;> omega
        · omega
  exact ⟨gOne, gTwo, bl3, bbThree, b3Low, g3Bound, eOne, eThree,
    bDomain, eCases⟩

#print axioms five_four_nine_fourth_restriction

/-- Only the E1=0 arm excludes this interval. The E1=1 arm is retained. -/
theorem five_four_nine_zero_fourth_not_fifteen_sixteen
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) : B 3 ≠ 15 ∧ B 3 ≠ 16 := by
  obtain ⟨gOne, gTwo, bCut, bBack, _bLow, _gBound, _eBack,
      eThree, _bDomain, eCases⟩ :=
    five_four_nine_fourth_restriction B G E U hU hB hG hNG hGrow
      hBG hGE hG0 hGsecond hE0 hC h0 h1 h2
  have eDomain : E 3 = 9 ∨ E 3 = 14 ∨ E 3 = 17 ∨ E 3 = 18 := by
    rcases eCases with hZero | hOne
    · exact hZero.2.2.2.2.2.2.2.2.2
    · have hOne' := hOne.1
      omega
  have bCarry : carry B 4 = B 3 / 10 := by
    change (B 3 + carry B 3) / 10 = B 3 / 10
    rw [bCut, Nat.add_zero]
  have bInner := backCarry_bounded B U 4 hB.2.2.1
  have bColumn := nongrowing B G U 3 hB hNG hBG (by omega)
  simp only [Nat.reduceAdd] at bColumn
  have gz : carry G 0 = 0 := rfl
  have gl1 : carry G 1 = 1 := by
    change (G 0 + carry G 0) / 10 = 1
    rw [hG0, gz]
  have gl2 : carry G 2 = 1 := by
    change (G 1 + carry G 1) / 10 = 1
    rw [gOne, gl1]
  have gl3 : carry G 3 = 1 := by
    change (G 2 + carry G 2) / 10 = 1
    rw [gTwo, gl2]
  have gCarry : carry G 4 = (G 3 + 1) / 10 := by
    change (G 3 + carry G 3) / 10 = (G 3 + 1) / 10
    rw [gl3]
  have hImpossible : 15 ≤ B 3 → B 3 ≤ 16 → False := by
    intro hLower hUpper
    have blOne : carry B 4 = 1 := by omega
    have gLower : 10 ≤ G 3 := by omega
    have gUpper : G 3 ≤ 13 := by omega
    have glOne : carry G 4 = 1 := by omega
    have eSame : E 3 = G 3 := by omega
    rcases eDomain with h | h | h | h <;> omega
  constructor
  · intro hFifteen
    exact hImpossible (by omega) (by omega)
  · intro hSixteen
    exact hImpossible (by omega) (by omega)

#print axioms five_four_nine_zero_fourth_not_fifteen_sixteen

private theorem nongrowing_nine_prefix
    (q r : Nat → Nat) (L a b : Nat)
    (hq : Admissible L q) (hNG : carry q L = 0)
    (hMap : ∀ i, i < L → nextColumns q L i = r i)
    (hL : 3 ≤ L) (h0 : q 0 = a) (h1 : q 1 = b) (h2 : q 2 = 9)
    (ha : a ≤ 4) (hb : b ≤ 3) (hBack : backCarry q L 3 = 1) :
    r 0 = 2 * a ∧ r 1 = 2 * b + 1 ∧ r 2 = 9 := by
  have qz : carry q 0 = 0 := rfl
  have ql1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [h0, qz]
    omega
  have ql2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [h1, ql1]
    omega
  have ql3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [h2, ql2]
  have qb0 : backCarry q L 0 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hNG
  have qr2 := backward q L 2 hq (by omega)
  simp only [Nat.reduceAdd] at qr2
  rw [h2, hBack] at qr2
  have qb2 : backCarry q L 2 = 1 := by omega
  have qr1 := backward q L 1 hq (by omega)
  simp only [Nat.reduceAdd] at qr1
  rw [h1, qb2] at qr1
  have qb1 : backCarry q L 1 = 0 := by omega
  have e0 := nongrowing q r L 0 hq hNG hMap (by omega)
  have e1 := nongrowing q r L 1 hq hNG hMap (by omega)
  have e2 := nongrowing q r L 2 hq hNG hMap (by omega)
  simp only [Nat.reduceAdd] at e0 e1 e2
  exact ⟨by omega, by omega, by omega⟩

/-- Exact successive row prefixes, derived from the full low context. -/
theorem low_zero_nine_successive_prefixes (q : Nat → Nat) (L : Nat)
    (hC : LowWordContext q L) (hL : 4 ≤ L)
    (h0 : q 0 = 1) (h1 : q 1 = 0) (h2 : q 2 = 9) :
    row1 q L 0 = 2 ∧ row1 q L 1 = 1 ∧ row1 q L 2 = 9 ∧
      row2 q L 0 = 4 ∧ row2 q L 1 = 3 ∧ row2 q L 2 = 9 ∧
      row3 q L 0 = 8 ∧ row3 q L 1 = 7 ∧ row3 q L 2 = 9 := by
  obtain ⟨haF, haH⟩ := row_admissibles q L hC
  obtain ⟨_hfTwo, _hhTwo, _hcut, hqBack, hfBack, hhBack, _hDomain⟩ :=
    low_zero_nine_third_domain q L hC hL h0 h1 h2
  obtain ⟨hf0, hf1, hf2⟩ :=
    nongrowing_nine_prefix q (row1 q L) L 1 0 hC.admissible
      hC.source_nongrowing (by intro i hi; rfl) (by omega)
      h0 h1 h2 (by decide) (by decide) hqBack
  have hfZero : row1 q L 0 = 2 := by omega
  have hfOne : row1 q L 1 = 1 := by omega
  obtain ⟨hh0, hh1, hh2⟩ :=
    nongrowing_nine_prefix (row1 q L) (row2 q L) L 2 1 haF
      hC.first_nongrowing (by intro i hi; rfl) (by omega)
      hfZero hfOne hf2 (by decide) (by decide) hfBack
  have hhZero : row2 q L 0 = 4 := by omega
  have hhOne : row2 q L 1 = 3 := by omega
  obtain ⟨hd0, hd1, hd2⟩ :=
    nongrowing_nine_prefix (row2 q L) (row3 q L) L 4 3 haH
      hC.second_nongrowing (by intro i hi; rfl) (by omega)
      hhZero hhOne hh2 (by decide) (by decide) hhBack
  exact ⟨hfZero, hfOne, hf2, hhZero, hhOne, hh2, by omega, by omega, hd2⟩

#print axioms low_zero_nine_successive_prefixes

/-- The true reflected G cut supplies the uniform zero-arm upper bound. -/
theorem five_four_nine_zero_reflected_upper
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) :
    G 3 ≤ 9 ∧ B 3 ≤ 14 ∧
      (10 ≤ E 3 → carry G 4 = 0 ∧ carry B 4 = 1 ∧
        E 3 + 10 = 2 * B 3 + backCarry B U 4) := by
  obtain ⟨gOne, gTwo, bCut, bBack, bLower, _gOldUpper, eBack,
      eThree, bDomain, _eCases⟩ :=
    five_four_nine_fourth_restriction B G E U hU hB hG hNG hGrow
      hBG hGE hG0 hGsecond hE0 hC h0 h1 h2
  have gBack : backCarry G U 3 = 0 := by omega
  have gReflected := backward G U 3 hG (by omega)
  simp only [Nat.reduceAdd] at gReflected
  have gUpper : G 3 ≤ 9 := by omega
  have bBound := hB.2.2.1 3 (by omega)
  have bCarry : carry B 4 = B 3 / 10 := by
    change (B 3 + carry B 3) / 10 = B 3 / 10
    rw [bCut, Nat.add_zero]
  have bCarryBound : carry B 4 ≤ 1 := by omega
  have bInner := backCarry_bounded B U 4 hB.2.2.1
  have bColumn := nongrowing B G U 3 hB hNG hBG (by omega)
  simp only [Nat.reduceAdd] at bColumn
  have bUpper : B 3 ≤ 14 := by omega
  refine ⟨gUpper, bUpper, ?_⟩
  intro hHigh
  have gz : carry G 0 = 0 := rfl
  have gl1 : carry G 1 = 1 := by
    change (G 0 + carry G 0) / 10 = 1
    rw [hG0, gz]
  have gl2 : carry G 2 = 1 := by
    change (G 1 + carry G 1) / 10 = 1
    rw [gOne, gl1]
  have gl3 : carry G 3 = 1 := by
    change (G 2 + carry G 2) / 10 = 1
    rw [gTwo, gl2]
  have gCarry : carry G 4 = (G 3 + 1) / 10 := by
    change (G 3 + carry G 3) / 10 = (G 3 + 1) / 10
    rw [gl3]
  have gSmall : G 3 ≤ 8 := by
    by_cases hNine : G 3 = 9
    · have glOne : carry G 4 = 1 := by omega
      omega
    · omega
  have glZero : carry G 4 = 0 := by omega
  have bReflected := backward B U 3 hB (by omega)
  simp only [Nat.reduceAdd] at bReflected
  have bNotNine : B 3 ≠ 9 := by
    intro hNine
    have blZero : carry B 4 = 0 := by omega
    have bInnerOne : backCarry B U 4 = 1 := by omega
    omega
  have bHigh : 12 ≤ B 3 := by
    rcases bDomain with hNine | hTwelve
    · exact False.elim (bNotNine hNine)
    · exact hTwelve
  have blOne : carry B 4 = 1 := by omega
  exact ⟨glZero, blOne, by omega⟩

#print axioms five_four_nine_zero_reflected_upper

/-- Correlated fourth columns of the SAME B/G/E rows in the zero arm. -/
theorem five_four_nine_zero_correlated_fourth
    (B G E : Nat → Nat) (U : Nat) (hU : 4 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) :
    (B 3 = 9 ∧ backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9) ∨
      (B 3 = 12 ∧ backCarry B U 4 = 0 ∧ G 3 = 4 ∧ E 3 = 14) ∨
      (B 3 = 13 ∧ backCarry B U 4 = 1 ∧ G 3 = 7 ∧ E 3 = 17) ∨
      (B 3 = 14 ∧ backCarry B U 4 = 0 ∧ G 3 = 8 ∧ E 3 = 18) ∨
      (B 3 = 14 ∧ backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9) := by
  obtain ⟨_gOne, _gTwo, bCut, bBack, _bLower, _gOldUpper, _eBack,
      eThree, bDomain, eCases⟩ :=
    five_four_nine_fourth_restriction B G E U hU hB hG hNG hGrow
      hBG hGE hG0 hGsecond hE0 hC h0 h1 h2
  obtain ⟨gUpper, bUpper, _hHigh⟩ :=
    five_four_nine_zero_reflected_upper B G E U hU hB hG hNG hGrow
      hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1
  have bCarry : carry B 4 = B 3 / 10 := by
    change (B 3 + carry B 3) / 10 = B 3 / 10
    rw [bCut, Nat.add_zero]
  have bInner := backCarry_bounded B U 4 hB.2.2.1
  have bColumn := nongrowing B G U 3 hB hNG hBG (by omega)
  simp only [Nat.reduceAdd] at bColumn
  have eDomain : E 3 = 9 ∨ E 3 = 14 ∨ E 3 = 17 ∨ E 3 = 18 := by
    rcases eCases with hZero | hOne
    · rcases hZero with ⟨_, _, _, _, _, _, _, _, _, hDomain⟩
      exact hDomain
    · have hOneEq := hOne.1
      omega
  rcases eDomain with hNine | hFourteen | hSeventeen | hEighteen
  · have gNine : G 3 = 9 := by omega
    by_cases bNine : B 3 = 9
    · exact Or.inl ⟨bNine, by omega, gNine, hNine⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by omega, by omega, gNine, hNine⟩)))
  · have gFour : G 3 = 4 := by omega
    exact Or.inr (Or.inl ⟨by omega, by omega, gFour, hFourteen⟩)
  · have gSeven : G 3 = 7 := by omega
    exact Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega, gSeven, hSeventeen⟩))
  · have gEight : G 3 = 8 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega, gEight, hEighteen⟩)))

#print axioms five_four_nine_zero_correlated_fourth


/-! The original body above is retained literally. The next genuine final-low
column distinguishes E3=9 from E3=18; no following band is supplied. -/

private theorem high_cut_next_domain
    (q f h d cq cf ch bq bf bh nq nf nh : Nat)
    (hqLo : 9 ≤ q) (hqHi : q ≤ 18) (hd : d ≤ 9)
    (hnq : nq ≤ 1) (hnf : nf ≤ 1) (hnh : nh ≤ 1)
    (hWeight : 4 * bq + 2 * bf + bh ≤ 5)
    (eBQ : bq = (q + nq) / 10)
    (eBF : bf = (f + nf) / 10)
    (eBH : bh = (h + nh) / 10)
    (eCQ : cq = (q + 1) / 10)
    (eCF : cf = (f + 1) / 10)
    (eCH : ch = (h + 1) / 10)
    (eQF : f + 10 * (cq + bq) = 2 * q + 1 + nq)
    (eFH : h + 10 * (cf + bf) = 2 * f + 1 + nf)
    (eHD : d + 10 * (ch + bh) = 2 * h + 1 + nh) :
    (q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 14) ∧
      (q = 10 → nq = 0) ∧ (q = 11 → nq = 1) ∧ (q = 14 → nq = 0) := by
  have hBQ : bq = 0 ∨ bq = 1 := by omega
  rcases hBQ with hZero | hOne
  · have hNine : q = 9 := by omega
    refine ⟨Or.inl hNine, ?_, ?_, ?_⟩ <;> intro he <;> omega
  · have hBF : bf = 0 := by omega
    have hFLow : f ≤ 9 := by omega
    have hQUpper : q ≤ 14 := by omega
    have hNotThirteen : q ≠ 13 := by
      intro hQ
      omega
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro hQ
      omega
    · intro hQ
      omega
    · intro hQ
      omega

private theorem eighteen_low_cut_step
    (q : Nat → Nat) (L i : Nat)
    (hC : LowWordContext q L) (hi : i < L)
    (hcut : TripleLowCut q L i)
    (hBack : backCarry q L i = 1 ∧
      backCarry (row1 q L) L i = 1 ∧ backCarry (row2 q L) L i = 1)
    (h18 : q i = 18) :
    carry q (i + 1) = 1 ∧ carry (row1 q L) (i + 1) = 1 ∧
      carry (row2 q L) (i + 1) = 1 ∧
      row1 q L i = 16 + backCarry q L (i + 1) ∧
      row2 q L i = 12 + 2 * backCarry q L (i + 1) +
        backCarry (row1 q L) L (i + 1) ∧
      row3 q L i = 4 + 4 * backCarry q L (i + 1) +
        2 * backCarry (row1 q L) L (i + 1) +
        backCarry (row2 q L) L (i + 1) ∧
      4 * backCarry q L (i + 1) +
        2 * backCarry (row1 q L) L (i + 1) +
        backCarry (row2 q L) L (i + 1) ≤ 5 := by
  obtain ⟨haF, haH⟩ := row_admissibles q L hC
  have bQ := backCarry_bounded q L (i + 1) hC.admissible.2.2.1
  have bF := backCarry_bounded (row1 q L) L (i + 1) haF.2.2.1
  have bH := backCarry_bounded (row2 q L) L (i + 1) haH.2.2.1
  have qNext : carry q (i + 1) = 1 := by
    change (q i + carry q i) / 10 = 1
    rw [h18, hcut.1]
  have eqQ := nongrowing q (row1 q L) L i hC.admissible
    hC.source_nongrowing (by intro j hj; rfl) hi
  rw [qNext, hBack.1, h18, hcut.1] at eqQ
  have hF : row1 q L i = 16 + backCarry q L (i + 1) := by omega
  have fNext : carry (row1 q L) (i + 1) = 1 := by
    change (row1 q L i + carry (row1 q L) i) / 10 = 1
    rw [hcut.2.1]
    omega
  have eqF := nongrowing (row1 q L) (row2 q L) L i haF
    hC.first_nongrowing (by intro j hj; rfl) hi
  rw [fNext, hBack.2.1, hcut.2.1] at eqF
  have hH : row2 q L i = 12 + 2 * backCarry q L (i + 1) +
      backCarry (row1 q L) L (i + 1) := by omega
  have hNext : carry (row2 q L) (i + 1) = 1 := by
    change (row2 q L i + carry (row2 q L) i) / 10 = 1
    rw [hcut.2.2]
    omega
  have eqH := nongrowing (row2 q L) (row3 q L) L i haH
    hC.second_nongrowing (by intro j hj; rfl) hi
  rw [hNext, hBack.2.2, hcut.2.2] at eqH
  have hD : row3 q L i = 4 + 4 * backCarry q L (i + 1) +
      2 * backCarry (row1 q L) L (i + 1) +
      backCarry (row2 q L) L (i + 1) := by omega
  have hLow := hC.whole_low i hi
  have hWeight : 4 * backCarry q L (i + 1) +
      2 * backCarry (row1 q L) L (i + 1) +
      backCarry (row2 q L) L (i + 1) ≤ 5 := by omega
  exact ⟨qNext, fNext, hNext, hF, hH, hD, hWeight⟩

theorem reverse_cut_nine_eighteen_next
    (q : Nat → Nat) (L i : Nat) (hC : LowWordContext q L)
    (hroom : i + 1 < L) (hcut : TripleLowCut q L i)
    (hBack : backCarry q L i = 1 ∧
      backCarry (row1 q L) L i = 1 ∧ backCarry (row2 q L) L i = 1) :
    (q i = 9 →
      row1 q L i = 9 ∧ row2 q L i = 9 ∧
      TripleLowCut q L (i + 1) ∧
      backCarry q L (i + 1) = 1 ∧
      backCarry (row1 q L) L (i + 1) = 1 ∧
      backCarry (row2 q L) L (i + 1) = 1 ∧
      (q (i + 1) = 9 ∨ q (i + 1) = 14 ∨ q (i + 1) = 17 ∨ q (i + 1) = 18)) ∧
    (q i = 18 →
      carry q (i + 1) = 1 ∧ carry (row1 q L) (i + 1) = 1 ∧
      carry (row2 q L) (i + 1) = 1 ∧
      row1 q L i = 16 + backCarry q L (i + 1) ∧
      row2 q L i = 12 + 2 * backCarry q L (i + 1) +
        backCarry (row1 q L) L (i + 1) ∧
      row3 q L i = 4 + 4 * backCarry q L (i + 1) +
        2 * backCarry (row1 q L) L (i + 1) +
        backCarry (row2 q L) L (i + 1) ∧
      4 * backCarry q L (i + 1) +
        2 * backCarry (row1 q L) L (i + 1) +
        backCarry (row2 q L) L (i + 1) ≤ 5 ∧
      (9 ≤ q (i + 1) →
        (q (i + 1) = 9 ∨ q (i + 1) = 10 ∨ q (i + 1) = 11 ∨
          q (i + 1) = 12 ∨ q (i + 1) = 14) ∧
        (q (i + 1) = 10 → backCarry q L (i + 1 + 1) = 0) ∧
        (q (i + 1) = 11 → backCarry q L (i + 1 + 1) = 1) ∧
        (q (i + 1) = 14 → backCarry q L (i + 1 + 1) = 0))) := by
  have hi : i < L := by omega
  refine ⟨?_, ?_⟩
  · intro h9
    obtain ⟨hf, hh, hs, hq, hfb, hhb⟩ := low_nine_continues q L i hC hi hcut h9
    have hDomain := reverse_cut_domain q L (i + 1) hC hroom hs hq hfb hhb
    exact ⟨hf, hh, hs, hq, hfb, hhb, hDomain⟩
  · intro h18
    obtain ⟨cq, cf, ch, hf, hh, hd, hWeight⟩ :=
      eighteen_low_cut_step q L i hC hi hcut hBack h18
    refine ⟨cq, cf, ch, hf, hh, hd, hWeight, ?_⟩
    intro hLower
    obtain ⟨haF, haH⟩ := row_admissibles q L hC
    have hUpper := hC.admissible.2.2.1 (i + 1) hroom
    have hLow := hC.whole_low (i + 1) hroom
    have bQ := backCarry_bounded q L (i + 1 + 1) hC.admissible.2.2.1
    have bF := backCarry_bounded (row1 q L) L (i + 1 + 1) haF.2.2.1
    have bH := backCarry_bounded (row2 q L) L (i + 1 + 1) haH.2.2.1
    have eBQ := backward q L (i + 1) hC.admissible hroom
    have eBF := backward (row1 q L) L (i + 1) haF hroom
    have eBH := backward (row2 q L) L (i + 1) haH hroom
    have eCQ : carry q (i + 1 + 1) = (q (i + 1) + 1) / 10 := by
      change (q (i + 1) + carry q (i + 1)) / 10 = (q (i + 1) + 1) / 10
      rw [cq]
    have eCF : carry (row1 q L) (i + 1 + 1) = (row1 q L (i + 1) + 1) / 10 := by
      change (row1 q L (i + 1) + carry (row1 q L) (i + 1)) / 10 =
        (row1 q L (i + 1) + 1) / 10
      rw [cf]
    have eCH : carry (row2 q L) (i + 1 + 1) = (row2 q L (i + 1) + 1) / 10 := by
      change (row2 q L (i + 1) + carry (row2 q L) (i + 1)) / 10 =
        (row2 q L (i + 1) + 1) / 10
      rw [ch]
    have eQF := nongrowing q (row1 q L) L (i + 1) hC.admissible
      hC.source_nongrowing (by intro j hj; rfl) hroom
    have eFH := nongrowing (row1 q L) (row2 q L) L (i + 1) haF
      hC.first_nongrowing (by intro j hj; rfl) hroom
    have eHD := nongrowing (row2 q L) (row3 q L) L (i + 1) haH
      hC.second_nongrowing (by intro j hj; rfl) hroom
    rw [cq] at eQF
    rw [cf] at eFH
    rw [ch] at eHD
    exact high_cut_next_domain
      (q (i + 1)) (row1 q L (i + 1)) (row2 q L (i + 1)) (row3 q L (i + 1))
      (carry q (i + 1 + 1)) (carry (row1 q L) (i + 1 + 1))
      (carry (row2 q L) (i + 1 + 1))
      (backCarry q L (i + 1)) (backCarry (row1 q L) L (i + 1))
      (backCarry (row2 q L) L (i + 1))
      (backCarry q L (i + 1 + 1)) (backCarry (row1 q L) L (i + 1 + 1))
      (backCarry (row2 q L) L (i + 1 + 1))
      hLower hUpper hLow bQ bF bH hWeight eBQ eBF eBH eCQ eCF eCH eQF eFH eHD

#print axioms reverse_cut_nine_eighteen_next


def B14EighteenNext (B E : Nat → Nat) (U : Nat) : Prop :=
  carry E 4 = 1 ∧ carry (row1 E (U + 1)) 4 = 1 ∧
    carry (row2 E (U + 1)) 4 = 1 ∧
    4 * backCarry E (U + 1) 4 +
      2 * backCarry (row1 E (U + 1)) (U + 1) 4 +
      backCarry (row2 E (U + 1)) (U + 1) 4 ≤ 5 ∧
    9 ≤ E 4 ∧
    (E 4 = 9 ∨ E 4 = 10 ∨ E 4 = 11 ∨ E 4 = 12 ∨ E 4 = 14) ∧
    (E 4 = 10 → backCarry E (U + 1) 5 = 0) ∧
    (E 4 = 11 → backCarry E (U + 1) 5 = 1) ∧
    (E 4 = 14 → backCarry E (U + 1) 5 = 0) ∧ B 4 ≤ 7 ∧ B 4 ≠ 3

def B14NineNext (B G E : Nat → Nat) (U : Nat) : Prop :=
  row1 E (U + 1) 3 = 9 ∧ row2 E (U + 1) 3 = 9 ∧
    TripleLowCut E (U + 1) 4 ∧
    backCarry E (U + 1) 4 = 1 ∧
    backCarry (row1 E (U + 1)) (U + 1) 4 = 1 ∧
    backCarry (row2 E (U + 1)) (U + 1) 4 = 1 ∧
    (E 4 = 9 ∨ E 4 = 14 ∨ E 4 = 17 ∨ E 4 = 18) ∧
    ((B 4 = 11 ∧ backCarry B U 5 = 1 ∧ G 4 = 4 ∧ E 4 = 14) ∨
     (B 4 = 13 ∧ backCarry B U 5 = 0 ∧ G 4 = 7 ∧ E 4 = 17) ∨
     (B 4 = 13 ∧ backCarry B U 5 = 1 ∧ G 4 = 8 ∧ E 4 = 18) ∨
     (B 4 = 14 ∧ backCarry B U 5 = 0 ∧ G 4 = 9 ∧ E 4 = 9))

private theorem b14_nine_next_cases
    (b g e cb cg bb bg : Nat)
    (hb : b ≤ 18) (hbb : bb ≤ 1) (hbg : bg ≤ 1)
    (eBB : 1 = (b + bb) / 10) (eBG : 0 = (g + bg) / 10)
    (eCB : cb = (b + 1) / 10) (eCG : cg = (g + 1) / 10)
    (mapBG : g + 10 * (cb + 1) = 2 * b + 1 + bb)
    (mapGE : e + 10 * cg = g + 10)
    (hDomain : e = 9 ∨ e = 14 ∨ e = 17 ∨ e = 18) :
    (b = 11 ∧ bb = 1 ∧ g = 4 ∧ e = 14) ∨
    (b = 13 ∧ bb = 0 ∧ g = 7 ∧ e = 17) ∨
    (b = 13 ∧ bb = 1 ∧ g = 8 ∧ e = 18) ∨
    (b = 14 ∧ bb = 0 ∧ g = 9 ∧ e = 9) := by
  have gLow : g ≤ 9 := by omega
  have cbOne : cb = 1 := by omega
  rcases hDomain with he | he | he | he
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))

private theorem b14_eighteen_next_range
    (b g e cb cg bb bg bg5 : Nat)
    (hg : g ≤ 18) (hbb : bb ≤ 1) (hbg5 : bg5 ≤ 1)
    (eBB : 0 = (b + bb) / 10) (eBG : bg = (g + bg5) / 10)
    (eCB : cb = (b + 1) / 10) (eCG : cg = g / 10)
    (mapBG : g + 10 * cb = 2 * b + 1 + bb)
    (mapGE : e + 10 * cg = g + 8 + bg) :
    9 ≤ e ∧
      ((e = 9 ∨ e = 10 ∨ e = 11 ∨ e = 12 ∨ e = 14) →
        b ≤ 7 ∧ b ≠ 3) := by
  have bLow : b ≤ 9 := by omega
  have gPositive : 1 ≤ g := by
    by_cases hb9 : b = 9
    · omega
    · omega
  have eLower : 9 ≤ e := by
    by_cases hg10 : g < 10
    · omega
    · omega
  refine ⟨eLower, ?_⟩
  intro hDomain
  have bUpper : b ≤ 7 := by
    rcases hDomain with he | he | he | he | he <;> omega
  have bNotThree : b ≠ 3 := by
    intro hb3
    rcases hDomain with he | he | he | he | he <;> omega
  exact ⟨bUpper, bNotThree⟩

theorem five_four_nine_b14_next
    (B G E : Nat → Nat) (U : Nat) (hU : 5 ≤ U)
    (hB : Admissible U B) (hG : Admissible U G)
    (hNG : carry B U = 0) (hGrow : carry G U = 1)
    (hBG : ∀ i, i < U → nextColumns B U i = G i)
    (hGE : ∀ i, i < U + 1 → nextColumns G U i = E i)
    (hG0 : G 0 = 10)
    (hGsecond : G 1 = 0 ∨ G 1 = 1 ∨ G 1 = 2 ∨
      G 1 = 9 ∨ G 1 = 10 ∨ G 1 = 11)
    (hE0 : E 0 = 1) (hC : LowWordContext E (U + 1))
    (h0 : B 0 = 5) (h1 : B 1 = 4) (h2 : B 2 = 9)
    (hE1 : E 1 = 0) (hB14 : B 3 = 14) :
    (backCarry B U 4 = 0 ∧ G 3 = 8 ∧ E 3 = 18 ∧ B14EighteenNext B E U) ∨
    (backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9 ∧ B14NineNext B G E U) := by
  have hU4 : 4 ≤ U := Nat.le_trans (by decide : 4 ≤ 5) hU
  have hi4 : 4 < U := Nat.lt_of_lt_of_le (by decide : 4 < 5) hU
  have hBase := five_four_nine_fourth_restriction
    B G E U hU4 hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2
  rcases hBase with
    ⟨gOne, gTwo, cBThree, bBThree, bLower, gUpper, eOneBack, eThreeEq, bCases, eCases⟩
  have hZero : E 2 = 9 ∧ TripleLowCut E (U + 1) 3 ∧
      backCarry E (U + 1) 3 = 1 ∧
      backCarry (row1 E (U + 1)) (U + 1) 3 = 1 ∧
      backCarry (row2 E (U + 1)) (U + 1) 3 = 1 := by
    rcases eCases with
      ⟨he0, he2, hf2, hh2, hd2, hcut, hbe, hbf, hbh, hdom⟩ |
      ⟨he1, he2, he3⟩
    · exact ⟨he2, hcut, hbe, hbf, hbh⟩
    · exact False.elim (Nat.zero_ne_one (hE1.symm.trans he1))
  have hNext := reverse_cut_nine_eighteen_next E (U + 1) 3 hC (by omega)
    hZero.2.1 ⟨hZero.2.2.1, hZero.2.2.2.1, hZero.2.2.2.2⟩
  simp only [Nat.reduceAdd] at hNext
  have hCorr := five_four_nine_zero_correlated_fourth
    B G E U hU4 hB hG hNG hGrow hBG hGE hG0 hGsecond hE0 hC h0 h1 h2 hE1
  have hFork :
      (backCarry B U 4 = 0 ∧ G 3 = 8 ∧ E 3 = 18) ∨
      (backCarry B U 4 = 1 ∧ G 3 = 9 ∧ E 3 = 9) := by
    rcases hCorr with h9 | h12 | h13 | h18 | hNine
    · have hx := h9.1
      omega
    · have hx := h12.1
      omega
    · have hx := h13.1
      omega
    · exact Or.inl h18.2
    · exact Or.inr hNine.2
  have cB4 : carry B 4 = 1 := by
    change (B 3 + carry B 3) / 10 = 1
    rw [hB14, cBThree]
  have cG1 : carry G 1 = 1 := by
    change (G 0 + 0) / 10 = 1
    rw [hG0]
  have cG2 : carry G 2 = 1 := by
    change (G 1 + carry G 1) / 10 = 1
    rw [gOne, cG1]
  have cG3 : carry G 3 = 1 := by
    change (G 2 + carry G 2) / 10 = 1
    rw [gTwo, cG2]
  have bG3 : backCarry G U 3 = 0 := eOneBack.symm.trans hE1
  have bB5 := backCarry_bounded B U 5 hB.2.2.1
  have bG5 := backCarry_bounded G U 5 hG.2.2.1
  have bG4 := backCarry_bounded G U 4 hG.2.2.1
  have B4Bound := hB.2.2.1 4 hi4
  have G4Bound := hG.2.2.1 4 hi4
  have eqBB := backward B U 4 hB hi4
  have eqBG := backward G U 4 hG hi4
  have eqBG3 := backward G U 3 hG (by omega)
  simp only [Nat.reduceAdd] at eqBB eqBG eqBG3
  have eqCB : carry B 5 = (B 4 + 1) / 10 := by
    change (B 4 + carry B 4) / 10 = (B 4 + 1) / 10
    rw [cB4]
  have eqMapBG := nongrowing B G U 4 hB hNG hBG hi4
  have eqMapGE := growing G E U 4 hG hGrow hGE (by decide) hi4
  simp only [Nat.reduceAdd, Nat.reduceSub] at eqMapBG eqMapGE
  rcases hFork with ⟨hBB4, hG3, hE3⟩ | ⟨hBB4, hG3, hE3⟩
  · refine Or.inl ⟨hBB4, hG3, hE3, ?_⟩
    have cG4 : carry G 4 = 0 := by
      change (G 3 + carry G 3) / 10 = 0
      rw [hG3, cG3]
    have eqCG : carry G 5 = G 4 / 10 := by
      change (G 4 + carry G 4) / 10 = G 4 / 10
      rw [cG4, Nat.add_zero]
    have eqBB0 : 0 = (B 4 + backCarry B U 5) / 10 := by
      simpa only [hBB4] using eqBB
    have mapBG : G 4 + 10 * carry B 5 = 2 * B 4 + 1 + backCarry B U 5 := by
      simpa only [cB4, hBB4, Nat.add_zero] using eqMapBG
    have mapGE : E 4 + 10 * carry G 5 = G 4 + 8 + backCarry G U 4 := by
      simpa only [cG4, bG3, hG3, Nat.add_zero] using eqMapGE
    have hRange := b14_eighteen_next_range
      (B 4) (G 4) (E 4) (carry B 5) (carry G 5)
      (backCarry B U 5) (backCarry G U 4) (backCarry G U 5)
      G4Bound bB5 bG5 eqBB0 eqBG eqCB eqCG mapBG mapGE
    rcases hNext.2 hE3 with ⟨ce, cf, ch, hf, hh, hd, hw, hDom⟩
    rcases hDom hRange.1 with ⟨hE4, hTen, hEleven, hFourteen⟩
    have hB4 := hRange.2 hE4
    exact ⟨ce, cf, ch, hw, hRange.1, hE4, hTen, hEleven, hFourteen, hB4.1, hB4.2⟩
  · refine Or.inr ⟨hBB4, hG3, hE3, ?_⟩
    have cG4 : carry G 4 = 1 := by
      change (G 3 + carry G 3) / 10 = 1
      rw [hG3, cG3]
    have hBG4 : backCarry G U 4 = 0 := by
      rw [bG3, hG3] at eqBG3
      omega
    have eqCG : carry G 5 = (G 4 + 1) / 10 := by
      change (G 4 + carry G 4) / 10 = (G 4 + 1) / 10
      rw [cG4]
    have eqBB1 : 1 = (B 4 + backCarry B U 5) / 10 := by
      simpa only [hBB4] using eqBB
    have eqBG0 : 0 = (G 4 + backCarry G U 5) / 10 := by
      simpa only [hBG4] using eqBG
    have mapBG : G 4 + 10 * (carry B 5 + 1) = 2 * B 4 + 1 + backCarry B U 5 := by
      simpa only [cB4, hBB4] using eqMapBG
    have mapGE : E 4 + 10 * carry G 5 = G 4 + 10 := by
      simpa only [cG4, bG3, hG3, hBG4, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] using eqMapGE
    rcases hNext.1 hE3 with ⟨hf, hh, hc, hbe, hbf, hbh, hDom⟩
    have hCases := b14_nine_next_cases
      (B 4) (G 4) (E 4) (carry B 5) (carry G 5) (backCarry B U 5) (backCarry G U 5)
      B4Bound bB5 bG5 eqBB1 eqBG0 eqCB eqCG mapBG mapGE hDom
    exact ⟨hf, hh, hc, hbe, hbf, hbh, hDom, hCases⟩

#print axioms B14EighteenNext
#print axioms B14NineNext
#print axioms five_four_nine_b14_next

end Direct196Nongrowth.KFourFiveFourNineUnitTwoDownstreamCore
