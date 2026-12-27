import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning

/-!
SOURCE_ONLY_UNCOMPILED. Continuation of the same actual196 U14=4 branch.
The entire prior pruning conclusion and its original telescope are retained.
The next-column bounds use the same physical rows and reflected carry equations.
No original support tuple is deleted by this conditional extension.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport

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

def FourFourFifteenthSupport (U : Nat → Nat) (L : Nat) : Prop :=
  carry U 15 = 0 ∧ carry (T U L) 15 = 1 ∧ carry (R U L) 15 = 1 ∧
  U 15 ≤ 4 ∧ T U L 15 = 2 * U 15 + carry U (L - 16) ∧
  (Q U L 9 = 1 →
    (U 15 = 0 ∨ U 15 = 1 ∨ U 15 = 2 ∨ U 15 = 4) ∧
    ((U 15 = 2 ∨ U 15 = 4) →
      R U L 15 = 9 ∧ Q U L 15 = 9 ∧ carry (R U L) (L - 16) = 0)) ∧
  (Q U L 9 = 2 → 2 ≤ U 15)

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

private theorem four_fifteenth_scalar (z a b c v w q d : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : (z + a) / 10 = 0)
    (hT : v = (z + 0) % 10 + (z + a) % 10)
    (hV : (v + b) / 10 = 0)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hC : d = (w + c) / 10)
    (hQ : q = (w + 1) % 10 + (w + c) % 10) :
    z ≤ 4 ∧ v = 2 * z + a ∧
    (d = 0 → z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4) ∧
    (d = 1 → 2 ≤ z) ∧
    (d = 0 → (z = 2 ∨ z = 4) → w = 9 ∧ q = 9 ∧ c = 0) := by
  have hza : z + a ≤ 9 := by omega
  have hvb : v + b ≤ 9 := by omega
  have hzLt : z < 10 := by omega
  have hzaLt : z + a < 10 := by omega
  have hSimple : v = z + (z + a) := by
    simpa only [Nat.add_zero, Nat.mod_eq_of_lt hzLt, Nat.mod_eq_of_lt hzaLt] using hT
  have hv : v = 2 * z + a := by omega
  have hzBound : z ≤ 4 := by omega
  have hzCases : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by omega
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  refine ⟨hzBound, hv, ?_, ?_, ?_⟩
  all_goals rcases hzCases with rfl | rfl | rfl | rfl | rfl
  all_goals rcases haCases with rfl | rfl
  all_goals rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals omega

private theorem physical_four_fifteenth
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hL : 17 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hThird : FourteenThirdColumn U L)
    (hFourth : FourteenFourthColumn U L) (hUfourteen : U 14 = 4) :
    FourFourFifteenthSupport U L := by
  have hi13 : 13 < L := by omega
  have hi15 : 15 < L := by omega
  obtain ⟨hU13, hT13, hR13, ha13, hb13, hJoin⟩ := hThird
  have hULow13 : carry U 13 = 1 := by
    have hbit := carry_bounded U L hU.2.2.1 13 (Nat.le_of_lt hi13)
    have he0 : T U L 13 = (U 13 + carry U 13) % 10 +
        (U 13 + carry U (L - 14)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 13 hi13 hU.2.2.2.1 hcU
    have he : 9 = (9 + carry U 13) % 10 + (9 + 0) % 10 := by
      simpa only [hU13, hT13, ha13] using he0
    omega
  have hTLow13 : carry (T U L) 13 = 1 := by
    have hbit := carry_bounded (T U L) L hT.2.2.1 13 (Nat.le_of_lt hi13)
    have he0 : R U L 13 = (T U L 13 + carry (T U L) 13) % 10 +
        (T U L 13 + carry (T U L) (L - 14)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 13 hi13 hT.2.2.2.1 hcT
    have he : 9 = (9 + carry (T U L) 13) % 10 + (9 + 0) % 10 := by
      simpa only [hT13, hR13, hb13] using he0
    omega
  have hRLow13 : carry (R U L) 13 = 1 := by
    have hbit := carry_bounded (R U L) L hR.2.2.1 13 (Nat.le_of_lt hi13)
    have he : Q U L 13 = (R U L 13 + carry (R U L) 13) % 10 +
        (R U L 13 + carry (R U L) (L - 14)) % 10 := by
      simpa only [Q, Nat.sub_sub] using
        folded_emission_no_overflow (R U L) L 13 hi13 hR.2.2.2.1 hcR
    rcases hJoin with ⟨_hq9, hq13, hc13⟩ | ⟨_hq9, hq13, hc13⟩
    · have he' : 9 = (9 + carry (R U L) 13) % 10 + (9 + 0) % 10 := by
        simpa only [hR13, hq13, hc13] using he
      omega
    · have he' : 0 = (9 + carry (R U L) 13) % 10 + (9 + 1) % 10 := by
        simpa only [hR13, hq13, hc13] using he
      omega
  have hULow14 : carry U 14 = 1 := by
    change (U 13 + carry U 13) / 10 = 1
    rw [hU13, hULow13]
  have hTLow14 : carry (T U L) 14 = 1 := by
    change (T U L 13 + carry (T U L) 13) / 10 = 1
    rw [hT13, hTLow13]
  have hRLow14 : carry (R U L) 14 = 1 := by
    change (R U L 13 + carry (R U L) 13) / 10 = 1
    rw [hR13, hRLow13]
  have hRegular : T U L 14 = 9 ∧ R U L 14 = 9 ∧
      carry U (L - 15) = 0 ∧ carry (T U L) (L - 15) = 0 ∧
      ((Q U L 9 = 1 ∧ Q U L 14 = 9 ∧ carry (R U L) (L - 15) = 0) ∨
       (Q U L 9 = 2 ∧ Q U L 14 = 0 ∧ carry (R U L) (L - 15) = 1)) := by
    rcases hFourth with hRegular | hThree
    · exact hRegular.2
    · have hwrong : U 14 = 3 := hThree.1
      omega
  obtain ⟨hT14, hR14, ha14, hb14, hJoinFour⟩ := hRegular
  have hULow15 : carry U 15 = 0 := by
    change (U 14 + carry U 14) / 10 = 0
    rw [hUfourteen, hULow14]
  have hTLow15 : carry (T U L) 15 = 1 := by
    change (T U L 14 + carry (T U L) 14) / 10 = 1
    rw [hT14, hTLow14]
  have hRLow15 : carry (R U L) 15 = 1 := by
    change (R U L 14 + carry (R U L) 14) / 10 = 1
    rw [hR14, hRLow14]
  have hURec15 : 0 = (U 15 + carry U (L - 16)) / 10 := by
    simpa only [Nat.sub_sub, ha14] using
      (folded_carry_transition U L 15 hi15 hU.2.2.2.1).2
  have hTRec15 : 0 = (T U L 15 + carry (T U L) (L - 16)) / 10 := by
    simpa only [Nat.sub_sub, hb14] using
      (folded_carry_transition (T U L) L 15 hi15 hT.2.2.2.1).2
  have hRRec15 : carry (R U L) (L - 15) =
      (R U L 15 + carry (R U L) (L - 16)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (R U L) L 15 hi15 hR.2.2.2.1).2
  have hT15form : T U L 15 = (U 15 + 0) % 10 +
      (U 15 + carry U (L - 16)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow15] using
      folded_emission_no_overflow U L 15 hi15 hU.2.2.2.1 hcU
  have hR15form : R U L 15 = (T U L 15 + 1) % 10 +
      (T U L 15 + carry (T U L) (L - 16)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow15] using
      folded_emission_no_overflow (T U L) L 15 hi15 hT.2.2.2.1 hcT
  have hQ15form : Q U L 15 = (R U L 15 + 1) % 10 +
      (R U L 15 + carry (R U L) (L - 16)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow15] using
      folded_emission_no_overflow (R U L) L 15 hi15 hR.2.2.2.1 hcR
  obtain ⟨hz, htForm, hZero, hOne, hEdges⟩ :=
    four_fifteenth_scalar (U 15) (carry U (L - 16))
      (carry (T U L) (L - 16)) (carry (R U L) (L - 16))
      (T U L 15) (R U L 15) (Q U L 15) (carry (R U L) (L - 15))
      (carry_bounded U L hU.2.2.1 (L - 16) (Nat.sub_le L 16))
      (carry_bounded (T U L) L hT.2.2.1 (L - 16) (Nat.sub_le L 16))
      (carry_bounded (R U L) L hR.2.2.1 (L - 16) (Nat.sub_le L 16))
      hURec15.symm hT15form hTRec15.symm hR15form hRRec15 hQ15form
  refine ⟨hULow15, hTLow15, hRLow15, hz, htForm, ?_, ?_⟩
  · intro hQnine
    have hd : carry (R U L) (L - 15) = 0 := by
      rcases hJoinFour with ⟨_hq9, _hq14, hc14⟩ | ⟨hq9, _hq14, _hc14⟩
      · exact hc14
      · omega
    exact ⟨hZero hd, hEdges hd⟩
  · intro hQnine
    have hd : carry (R U L) (L - 15) = 1 := by
      rcases hJoinFour with ⟨hq9, _hq14, _hc14⟩ | ⟨_hq9, _hq14, hc14⟩
      · omega
      · exact hc14
    exact hOne hd

theorem actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support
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
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 4 →
      FourFourFifteenthSupport (columnSum d L) L) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenFourthColumnPruning.actual196_0001000_ten_eight_seventeen_fourteen_fourth_column_pruning
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hUten hUfourteen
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
  exact physical_four_fifteenth (columnSum d L) L hUad hTad hRad hL17
    hcU hcT hcR (hOld.1.1.2 hUten) (hOld.1.2 hUten) hUfourteen

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport
