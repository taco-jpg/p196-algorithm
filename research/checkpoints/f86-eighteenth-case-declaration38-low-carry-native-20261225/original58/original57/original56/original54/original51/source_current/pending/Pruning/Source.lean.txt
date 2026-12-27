import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn

/-!
SOURCE_ONLY_UNCOMPILED. Same-history pruning of two fourth-column correlations.
The complete FourthColumn conclusion and its original public telescope are retained.
The added conclusion uses the actual grown B/C/D rows and terminal small-row bound.
No finite-model evaluation, Lean execution or native acceptance is claimed here.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem first_eight_coordinates (q : Nat → Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] =
      [a0, a1, a2, a3, a4, a5, a6, a7]) :
    q 0 = a0 ∧ q 1 = a1 ∧ q 2 = a2 ∧ q 3 = a3 ∧
      q 4 = a4 ∧ q 5 = a5 ∧ q 6 = a6 ∧ q 7 = a7 := by
  obtain ⟨h0, h⟩ := List.cons.inj h
  obtain ⟨h1, h⟩ := List.cons.inj h
  obtain ⟨h2, h⟩ := List.cons.inj h
  obtain ⟨h3, h⟩ := List.cons.inj h
  obtain ⟨h4, h⟩ := List.cons.inj h
  obtain ⟨h5, h⟩ := List.cons.inj h
  obtain ⟨h6, h⟩ := List.cons.inj h
  obtain ⟨h7, _⟩ := List.cons.inj h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem grand_width_fifteen (A : Nat → Nat) (V x : Nat)
    (hA : Admissible V A) (hV : 8 ≤ V) (hx : 4 ≤ x)
    (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA4 : A 4 = 7)
    (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = x + 7) :
    15 ≤ V := by
  by_cases hV15 : 15 ≤ V
  · exact hV15
  · have hCases : V = 8 ∨ V = 9 ∨ V = 10 ∨ V = 11 ∨
        V = 12 ∨ V = 13 ∨ V = 14 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs : A 1 = A 6 := hA.2.2.2.1 1 (by decide)
      rw [hA1, hA6] at hs
      omega
    · have hs : A 2 = A 6 := hA.2.2.2.1 2 (by decide)
      rw [hA2, hA6] at hs
      omega
    · have hs : A 4 = A 5 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA5] at hs
      omega
    · have hs : A 4 = A 6 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA6] at hs
      omega
    · have hs : A 5 = A 6 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA6] at hs
      omega
    · have hs : A 5 = A 7 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA7] at hs
      omega
    · have hs : A 6 = A 7 := hA.2.2.2.1 6 (by decide)
      rw [hA6, hA7] at hs
      omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_growing_data
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) ∧
    (∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) j ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hB : Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) := by
    have h := NormalizationBridge.canonical_admissible
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    simpa only [← hBrow] using h
  have hsmall := canonical_three_nongrowth_small
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7
  exact ⟨hB, by simpa only [← hBrow] using hsmall⟩

private theorem actual_width_seventeen
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10)
    (hUfour : columnSum d L 4 = 9)
    (hUfive : columnSum d L 5 = 8)
    (hUseven : columnSum d L 7 = 4) :
    17 ≤ L := by
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, _hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, _hLten, _hNextCases,
        a, _p, V, W, ha, _hp, hVeight, hWV, hLW, _hGrowA, _hGrowP,
        _hAP, _hPU, hGrand, _hPred, _hPcut⟩ := hEight
      have hAad : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      have hGrand' : [columnSum a V 0, columnSum a V 1, columnSum a V 2, columnSum a V 3,
          columnSum a V 4, columnSum a V 5, columnSum a V 6, columnSum a V 7] =
          [9,16,11,9,7,2,9,11] := by
        simpa only [hUseven] using hGrand
      obtain ⟨_hA0,hA1,hA2,_hA3,hA4,hA5,hA6,hA7⟩ :=
        first_eight_coordinates (columnSum a V) 9 16 11 9 7 2 9 11 hGrand'
      have hV15 : 15 ≤ V := grand_width_fifteen (columnSum a V) V 4 hAad hVeight
        (by decide) hA1 hA2 hA4 hA5 hA6 hA7
      omega
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

private theorem q_two_three_zero (U : Nat → Nat) (L : Nat)
    (hQnine : Q U L 9 = 2)
    (hTwo : FourteenTwoColumnPlateau U L)
    (hThird : FourteenThirdColumn U L) :
    Q U L 11 = 0 ∧ Q U L 12 = 0 ∧ Q U L 13 = 0 := by
  obtain ⟨_hU11,_hU12,_hT11,_hT12,_hR11,_hR12,
    _hUcut12,_hUcut13,_hTcut12,_hTcut13,hTwoJoin⟩ := hTwo
  obtain ⟨_hU13,_hT13,_hR13,_hUcut14,_hTcut14,hThirdJoin⟩ := hThird
  have hFirst : Q U L 11 = 0 ∧ Q U L 12 = 0 := by
    rcases hTwoJoin with hOne | hTwo
    · have hOneNine := hOne.1
      omega
    · exact ⟨hTwo.2.1, hTwo.2.2.1⟩
  have hLast : Q U L 13 = 0 := by
    rcases hThirdJoin with hOne | hTwo
    · have hOneNine := hOne.1
      omega
    · exact hTwo.2.1
  exact ⟨hFirst.1, hFirst.2, hLast⟩

private theorem grown_zero_zero_three_eight
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 15 ≤ L)
    (hg : carry q L = 1)
    (h11 : q 11 = 0) (h12 : q 12 = 0) (h13 : q 13 = 0)
    (h14 : q 14 = 12 ∨ q 14 = 17) :
    nextColumns q L 12 = 0 ∧ nextColumns q L 13 = 0 ∧
    (nextColumns q L 14 = 3 ∨ nextColumns q L 14 = 8) := by
  have hi11 : 11 < L := by omega
  have hi12 : 12 < L := by omega
  have hi13 : 13 < L := by omega
  have hi14 : 14 < L := by omega
  have hLow11 : carry q 11 ≤ 1 :=
    carry_bounded q L hq.2.2.1 11 (by omega)
  have hLow12 : carry q 12 = 0 := by
    change (q 11 + carry q 11) / 10 = 0
    rw [h11]
    omega
  have hLow13 : carry q 13 = 0 := by
    change (q 12 + carry q 12) / 10 = 0
    rw [h12, hLow12]
  have hLow14 : carry q 14 = 0 := by
    change (q 13 + carry q 13) / 10 = 0
    rw [h13, hLow13]
  have hBit13 : carry q (L - 13) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - 13) (Nat.sub_le L 13)
  have hBit14 : carry q (L - 14) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - 14) (Nat.sub_le L 14)
  have hBit15 : carry q (L - 15) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - 15) (Nat.sub_le L 15)
  have hHigh12 : carry q (L - 12) = 0 := by
    have he : carry q (L - 12) = (q 12 + carry q (L - 13)) / 10 := by
      simpa only [Nat.sub_sub] using (folded_carry_transition q L 12 hi12 hq.2.2.2.1).2
    rw [h12] at he
    omega
  have hHigh13 : carry q (L - 13) = 0 := by
    have he : carry q (L - 13) = (q 13 + carry q (L - 14)) / 10 := by
      simpa only [Nat.sub_sub] using (folded_carry_transition q L 13 hi13 hq.2.2.2.1).2
    rw [h13] at he
    omega
  have hDelay11 : extended q L (L - 12) = 0 := by
    have he : extended q L (L - 12) = (q 11 + carry q (L - 12)) % 10 := by
      simpa only [Nat.sub_sub] using folded_delay_update q L 11 hi11 hq.2.2.2.1
    rw [h11, hHigh12] at he
    exact he
  have hDelay12 : extended q L (L - 13) = 0 := by
    have he : extended q L (L - 13) = (q 12 + carry q (L - 13)) % 10 := by
      simpa only [Nat.sub_sub] using folded_delay_update q L 12 hi12 hq.2.2.2.1
    rw [h12, hHigh13] at he
    exact he
  have hB12 : nextColumns q L 12 = 0 := by
    have he := folded_emission_overflow q L 12 hi12 hg
    rw [h12, hLow12, hDelay11] at he
    exact he
  have hB13 : nextColumns q L 13 = 0 := by
    have he := folded_emission_overflow q L 13 hi13 hg
    rw [h13, hLow13, hDelay12] at he
    exact he
  have hHigh14 : carry q (L - 14) = 1 := by
    have he : carry q (L - 14) = (q 14 + carry q (L - 15)) / 10 := by
      simpa only [Nat.sub_sub] using (folded_carry_transition q L 14 hi14 hq.2.2.2.1).2
    rcases h14 with h14 | h14
    all_goals rw [h14] at he
    all_goals omega
  have hDelay13 : extended q L (L - 14) = 1 := by
    have he : extended q L (L - 14) = (q 13 + carry q (L - 14)) % 10 := by
      simpa only [Nat.sub_sub] using folded_delay_update q L 13 hi13 hq.2.2.2.1
    rw [h13, hHigh14] at he
    exact he
  have hB14 : nextColumns q L 14 = 3 ∨ nextColumns q L 14 = 8 := by
    have he := folded_emission_overflow q L 14 hi14 hg
    rw [hLow14, Nat.add_zero, hDelay13] at he
    rcases h14 with h14 | h14
    · left
      rw [h14] at he
      exact he
    · right
      rw [h14] at he
      exact he
  exact ⟨hB12, hB13, hB14⟩

private theorem three_eight_double_large (b c x y : Nat)
    (hb : b ≤ 1) (hc : c ≤ 1) (hx : x = 3 ∨ x = 8)
    (hy : y = x % 10 + (x + b) % 10) :
    12 ≤ y % 10 + (y + c) % 10 := by
  rcases hx with rfl | rfl <;> omega

private theorem zero_zero_three_eight_impossible
    (B : Nat → Nat) (W : Nat) (hB : Admissible W B) (hW : 15 ≤ W)
    (hcB : carry B W = 0)
    (hcC : carry (nextColumns B W) W = 0)
    (hB12 : B 12 = 0) (hB13 : B 13 = 0) (hB14 : B 14 = 3 ∨ B 14 = 8)
    (hsmall : nextColumns (nextColumns B W) W 14 ≤ 9) :
    False := by
  let C := nextColumns B W
  have hC : Admissible W C := by
    simpa only [C, nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B W hB
  have hi13 : 13 < W := by omega
  have hi14 : 14 < W := by omega
  have hLowB12 : carry B 12 ≤ 1 :=
    carry_bounded B W hB.2.2.1 12 (by omega)
  have hLowB13 : carry B 13 = 0 := by
    change (B 12 + carry B 12) / 10 = 0
    rw [hB12]
    omega
  have hLowB14 : carry B 14 = 0 := by
    change (B 13 + carry B 13) / 10 = 0
    rw [hB13, hLowB13]
  have hBBit14 : carry B (W - 14) ≤ 1 :=
    carry_bounded B W hB.2.2.1 (W - 14) (Nat.sub_le W 14)
  have hBBit15 : carry B (W - 15) ≤ 1 :=
    carry_bounded B W hB.2.2.1 (W - 15) (Nat.sub_le W 15)
  have hCBit15 : carry C (W - 15) ≤ 1 :=
    carry_bounded C W hC.2.2.1 (W - 15) (Nat.sub_le W 15)
  have hC13 : C 13 ≤ 1 := by
    have he : C 13 =
        (B 13 + carry B 13) % 10 + (B 13 + carry B (W - 14)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B W 13 hi13 hB.2.2.2.1 hcB
    rw [hB13, hLowB13] at he
    omega
  have hLowC13 : carry C 13 ≤ 1 :=
    carry_bounded C W hC.2.2.1 13 (by omega)
  have hLowC14 : carry C 14 = 0 := by
    change (C 13 + carry C 13) / 10 = 0
    omega
  have hEmitB14 : C 14 = B 14 % 10 + (B 14 + carry B (W - 15)) % 10 := by
    have he : C 14 =
        (B 14 + carry B 14) % 10 + (B 14 + carry B (W - 15)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B W 14 hi14 hB.2.2.2.1 hcB
    rw [hLowB14, Nat.add_zero] at he
    exact he
  have hEmitC14 : nextColumns C W 14 =
      C 14 % 10 + (C 14 + carry C (W - 15)) % 10 := by
    have he := folded_emission_no_overflow C W 14 hi14 hC.2.2.2.1 hcC
    simpa only [Nat.sub_sub, hLowC14, Nat.add_zero] using he
  have hLarge := three_eight_double_large
    (carry B (W - 15)) (carry C (W - 15)) (B 14) (C 14)
    hBBit15 hCBit15 hB14 hEmitB14
  rw [← hEmitC14] at hLarge
  change nextColumns C W 14 ≤ 9 at hsmall
  omega

theorem actual196_0001000_ten_eight_seventeen_fourteen_fourth_column_pruning
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    (
    (
    (
    (
    ((OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      OuterElevenTenEightSeventeenTwentySupport.NinePlateau
        (nextColumns (Q (columnSum d L) L) L) (L + 1) ∧
      QFourTwelfthSupport (columnSum d L 10) (columnSum d L 11)
        (Q (columnSum d L) L 11)
        (carry (columnSum d L) (L - 12))
        (carry (T (columnSum d L) L) (L - 12))
        (carry (R (columnSum d L) L) (L - 12)))) ∧
    SeventeenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2) ∧
    Q (columnSum d L) L 9 ≠ 4 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9) ∧
    TwelveSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
      columnSum d L 11 ≤ columnSum d L 10 + 1)
    ) ∧
    (columnSum d L 10 = 14 → FourteenTwoColumnPlateau (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenThirdColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenFourthColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenFourthColumn.actual196_0001000_ten_eight_seventeen_fourteen_fourth_column
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hUten
  have hTwo := hOld.1.1.2 hUten
  have hThird := hOld.1.2 hUten
  have hFourth := hOld.2 hUten
  rcases hFourth with hRegular | hThree
  · obtain ⟨_hU14,_hT14,_hR14,_hUcut,_hTcut,hJoin⟩ := hRegular
    rcases hJoin with hOne | hTwo
    · have hQ14 := hOne.2.1
      exact ⟨by omega, by omega⟩
    · have hQ14 := hTwo.2.1
      exact ⟨by omega, by omega⟩
  · obtain ⟨_hU14,hQnine,_hT14,_hR14,_hQ14⟩ := hThree
    obtain ⟨hQ11,hQ12,hQ13⟩ :=
      q_two_three_zero (columnSum d L) L hQnine hTwo hThird
    have hL17 : 17 ≤ L := actual_width_seventeen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven
    have hUad : Admissible L (columnSum d L) :=
      NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
    have hTad : Admissible L (T (columnSum d L) L) := by
      simpa only [T, nextWidth, hcU, if_true] using
        NormalizationBridge.admissible_next (columnSum d L) L hUad
    have hRad : Admissible L (R (columnSum d L) L) := by
      simpa only [R, nextWidth, hcT, if_true] using
        NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad
    have hQad : Admissible L (Q (columnSum d L) L) := by
      simpa only [Q, nextWidth, hcR, if_true] using
        NormalizationBridge.admissible_next (R (columnSum d L) L) L hRad
    obtain ⟨hB,hDsmall⟩ :=
      actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
    have hnot : ¬ (Q (columnSum d L) L 14 = 12 ∨ Q (columnSum d L) L 14 = 17) := by
      intro hbad
      obtain ⟨hB12,hB13,hB14⟩ :=
        grown_zero_zero_three_eight (Q (columnSum d L) L) L hQad (by omega)
          hg hQ11 hQ12 hQ13 hbad
      exact zero_zero_three_eight_impossible
        (nextColumns (Q (columnSum d L) L) L) (L + 1) hB (by omega)
        h0 h1 hB12 hB13 hB14 (hDsmall 14 (by omega))
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_fourth_column_pruning

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning
