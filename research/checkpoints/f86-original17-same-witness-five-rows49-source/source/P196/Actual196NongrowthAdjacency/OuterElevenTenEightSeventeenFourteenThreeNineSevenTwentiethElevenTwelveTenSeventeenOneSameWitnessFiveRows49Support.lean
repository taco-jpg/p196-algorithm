import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support
import SeventeenOneU26OneReturn40FiveRows49

/-! Source-only attachment of the checked FiveRows49 restriction to the same original17 witnesses.
The complete High100 conclusion is retained. No additional caller premise or native execution. -/

namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessFiveRows49Support
open P196.Actual196NongrowthAdjacency
open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

open P196.Research.Original17CheckedExitWitnessPorts

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support

abbrev FiveRows49Result (P U : Nat → Nat) (L : Nat) : Prop :=
U 28=12 →
    U 29=9 →
    U 31=9 →
    P 31=16 →
    U 32=6 →
    Q U L 32=9 →
    U 33=9 →
    U 35=9 →
    Q U L 35=0 →
    Q U L 36=1 →
    Q U L 37=8 →
    Q U L 40=1 →
    (Q U L 42=15 → Q U L 44=15 → U 46=4 →
      U 49≠6 ∧
      ((Q U L 48=3 ∧ carry U 50=0 ∧ carry (T U L) 50=1 ∧ carry (R U L) 50=1 ∧
        ((U 49=8 ∧ T U L 49=17 ∧ R U L 49=15 ∧ Q U L 49=10 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=8 ∧ T U L 49=18 ∧ R U L 49=17 ∧ Q U L 49=15 ∧ (P 49=3 ∨ P 49=12) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1))) ∨
       (Q U L 48=12 ∧ carry U 50=1 ∧ carry (T U L) 50=0 ∧ carry (R U L) 50=0 ∧
        ((U 49=10 ∧ T U L 49=1 ∧ R U L 49=3 ∧ Q U L 49=6 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=10 ∧ T U L 49=2 ∧ R U L 49=5 ∧ Q U L 49=10 ∧ (P 49=4 ∨ P 49=13) ∧
          carry U (L-50)=1 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=0) ∨
         (U 49=11 ∧ T U L 49=3 ∧ R U L 49=7 ∧ Q U L 49=15 ∧ P 49=5 ∧
          carry U (L-50)=0 ∧ carry (T U L) (L-50)=0 ∧ carry (R U L) (L-50)=1)))))

abbrev FiveRows49GuardedPort (d p : Nat → Nat) (L W : Nat) : Prop :=
  Q (columnSum d L) L 23 = 1 → Q (columnSum d L) L 24 = 9 →
  Q (columnSum d L) L 25 = 9 → columnSum d L 26 = 1 →
  columnSum d L 27 = 9 →
  FiveRows49Result (columnSum p W) (columnSum d L) L

abbrev FiveRows49Witness (t : Nat) (d a p : Nat → Nat) (L V W : Nat) : Prop :=
  High100Witness t d a p L V W ∧ FiveRows49GuardedPort d p L W

abbrev GuardedFiveRows49WitnessConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
(columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        FiveRows49Witness t d a p L V W)

abbrev FullFiveRows49Conclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=
  FullHigh100Conclusion t d L ∧ GuardedFiveRows49WitnessConclusion t d L

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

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

private theorem same_original_witness_five_rows49_port
    (t : Nat) (d a p : Nat → Nat) (L V W : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQ20twelve : Q (columnSum d L) L 20 = 12)
    (hQ21ten : Q (columnSum d L) L 21 = 10)
    (hQ22seventeen : Q (columnSum d L) L 22 = 17)
    (hBody : Forward26Witness t d a p L V W)
    : FiveRows49GuardedPort d p L W := by
  intro hQ23one hQ24nine hQ25nine hU26one hU27nine
  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40
  have hOld := hBody.1.1
  have hFrame := hOld.1
  have hA0 := hOld.2.1.1
  have hRows23 := hOld.2.2.2
  have hRows24 := (hBody.1.2 hQ23one).2.2.2.2.2.2
  have h25 := (hBody.2 hQ23one).1
  obtain ⟨ha, hp, _, hWV, hLW, hGrowA, hGrowP, hAP, hPU, _⟩ := hFrame
  have hR23 : R (columnSum d L) L 23 = 0 := by
    rcases hRows23 with hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow
    · exact hRow.2.2.2.1
    · exact False.elim ((by decide : (2 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (6 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (7 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (8 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (10 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (11 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (12 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (15 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (16 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (17 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
  have hA : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have hP : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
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
  have hRows25 := h25.2.2.2.2.2
  have hOne25 : columnSum p W 24 = 7 ∧
      (columnSum p W 25 = 2 ∨ columnSum p W 25 = 11) ∧
      columnSum d L 25 = 9 ∧ T (columnSum d L) L 25 = 9 ∧
      R (columnSum d L) L 25 = 9 ∧ Q (columnSum d L) L 25 = 9 ∧
      carry (columnSum d L) (L - 26) = 0 ∧
      carry (T (columnSum d L) L) (L - 26) = 0 ∧
      carry (R (columnSum d L) L) (L - 26) = 1 := by
    rcases hRows25 with hFirst | hOther
    · exact hFirst
    · have hBit := row_bit (R (columnSum d L) L) L (L - 26) hRad (Nat.sub_le L 26)
      have hSmall : 1 + carry (R (columnSum d L) L) (L - 26) ≤ 2 :=
        Nat.add_le_add_left hBit 1
      have hBad : 9 = 1 + carry (R (columnSum d L) L) (L - 26) :=
        hQ25nine.symm.trans hOther.2.2.2.2.2.1
      have hNineSmall : (9 : Nat) ≤ 2 := hBad.symm ▸ hSmall
      exact False.elim ((by decide : ¬ (9 : Nat) ≤ 2) hNineSmall)
  obtain ⟨hP24seven, hP25, hU25, hT25, hR25, _, hUh26, hTh26, hRh26⟩ := hOne25
  have hOne24 : columnSum d L 24 = 17 ∧
      T (columnSum d L) L 24 = 14 ∧ R (columnSum d L) L 24 = 9 := by
    rcases hRows24 with hRow | hRow | hRow
    · exact ⟨hRow.2.1, hRow.2.2.1, hRow.2.2.2.1⟩
    · exact False.elim ((by decide : (8 : Nat) ≠ 7) (hRow.1.symm.trans hP24seven))
    · exact False.elim ((by decide : (8 : Nat) ≠ 7) (hRow.1.symm.trans hP24seven))
  have hV26 := h25.1
  have hA24 := h25.2.2.1
  have hAl25 := h25.2.2.2.1
  have hPl25 := h25.2.2.2.2.1
  rw [hP24seven] at hA24
  simp only [Nat.reduceSub] at hA24
  obtain ⟨hB, hsmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal

  exact (P196.Research.SeventeenOneU26OneReturn40FiveRows49.same_u26_one_return40_five_rows49
    (columnSum a V) (columnSum p W) (columnSum d L) V W L hA hP hUad hTad hRad hQad hB hV26 hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hg h0 h1 hsmall hQ20twelve hQ21ten hQ22seventeen hQ23one hQ24nine hQ25nine hOne24.1 hOne24.2.1 hR23 hOne24.2.2 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26one hU27nine
    h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40).2

theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_five_rows49_support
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
    FullFiveRows49Conclusion t d L := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrevious : FullHigh100Conclusion t d L :=
    P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessHigh100Support.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_high100_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrevious, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hExisting⟩ :=
    hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  have hParent : ParentWitness t d a p L V W := hExisting.1.1.1
  have hForward : Forward26Witness t d a p L V W := hParent.1.1.1.1
  refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hExisting, ?_⟩
  exact same_original_witness_five_rows49_port
    t d a p L V W hcan hcU hcT hcR hg h0 h1 h2 hpal hQ20twelve hQ21ten hQ22seventeen hForward

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_same_witness_five_rows49_support
end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneSameWitnessFiveRows49Support
