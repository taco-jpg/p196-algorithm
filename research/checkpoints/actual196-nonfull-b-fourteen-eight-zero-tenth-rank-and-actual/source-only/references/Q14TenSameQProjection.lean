import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The unchanged V8ten history is projected to a safe coupled family of fifteen
SAME Q tenth prefixes. The Q7eight branch is retained explicitly.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory

private theorem ten_q_tenth_choices
    (Q7 Q8 Q9 low8 low9 high8 high9 high10 A9 : Nat)
    (previous : (Q7=8 ∧ low8=0) ∨ (Q7=17 ∧ low8=1))
    (q8Bound : Q8≤18) (q9Bound : Q9≤18)
    (h8Bit : high8≤1) (h9Bit : high9≤1) (_h10Bit : high10≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (reverse9 : high9=(Q9+high10)/10)
    (nextLow : low9=(Q8+low8)/10)
    (growth8 : 8=(Q8+low8)%10+(Q7+high8)%10)
    (growth9 : A9=(Q9+low9)%10+(Q8+high9)%10)
    (aCases : A9=2 ∨ A9=3 ∨ A9=4) :
    (((Q7=8 ∨ Q7=17) ∧ Q8=0 ∧
        (Q9=2 ∨ Q9=3 ∨ Q9=4 ∨ Q9=11 ∨ Q9=12 ∨ Q9=13)) ∨
      (Q7=17 ∧ Q8=9 ∧ (Q9=11 ∨ Q9=12 ∨ Q9=13))) := by
  have eighth :
      (Q7=8 ∧ Q8=0 ∧ low9=0) ∨
      (Q7=17 ∧ Q8=0 ∧ low9=0) ∨
      (Q7=17 ∧ Q8=9 ∧ low9=1 ∧ high9=1) := by
    have bit : high8=0 ∨ high8=1 := by omega
    rcases previous with ⟨qEight,lZero⟩ | ⟨qSeventeen,lOne⟩
    · rcases bit with zero | one
      · rw [qEight,lZero,zero] at growth8
        exact Or.inl ⟨qEight,by omega,by omega⟩
      · rw [qEight,lZero,one] at growth8
        omega
    · rcases bit with zero | one
      · rw [qSeventeen,lOne,zero] at growth8
        exact Or.inr (Or.inl ⟨qSeventeen,by omega,by omega⟩)
      · rw [qSeventeen,lOne,one] at growth8
        exact Or.inr (Or.inr ⟨qSeventeen,by omega,by omega,by omega⟩)
  have zeroNext (zero : Q8=0) (lZero : low9=0) :
      Q9=2 ∨ Q9=3 ∨ Q9=4 ∨ Q9=11 ∨ Q9=12 ∨ Q9=13 := by
    rw [zero,lZero] at growth9
    have bit : high9=0 ∨ high9=1 := by omega
    rcases bit with low | high
    · rw [low] at growth9 reverse9
      rcases aCases with two | three | four
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · rw [high] at growth9 reverse9
      rcases aCases with two | three | four
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  rcases eighth with low | middle | high
  · exact Or.inl ⟨Or.inl low.1,low.2.1,zeroNext low.2.1 low.2.2⟩
  · exact Or.inl ⟨Or.inr middle.1,middle.2.1,zeroNext middle.2.1 middle.2.2⟩
  · have ninth : Q9=11 ∨ Q9=12 ∨ Q9=13 := by
      rw [high.2.1,high.2.2.1,high.2.2.2] at growth9
      rw [high.2.2.2] at reverse9
      rcases aCases with two | three | four
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    exact Or.inr ⟨high.1,high.2.1,ninth⟩

theorem supplied_fourteen_twelve_ten_tenth_prefix
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    (((columnSum e9 J 7=8 ∨ columnSum e9 J 7=17) ∧ columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=2 ∨ columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=11 ∨ columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 7=17 ∧ columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=11 ∨ columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,columnSum e9 J 7,columnSum e9 J 8,columnSum e9 J 9] := by
  have common := history.previous
  have sixth := common.1.1.1.1
  have earlier := common.1.1.1.2.1
  have fourteen := history.selection.1
  have twelve := history.selection.2.1
  have inner := common.1
  obtain ⟨correlated,_uFourteen,gFour,_selected⟩ := inner
  obtain ⟨_base,_fSixNine,eLow7,fLow7,aLow7,fHigh7,_gHigh7,profiles⟩ :=
    correlated
  have eHigh7 : DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 := by
    rcases profiles with low | middle | high
    · obtain ⟨qThirteen,_vSix,_eThirteen,_fSix,_aTwelve,
        _uFourteen,_gFour,_eHigh,_aHigh,_gLow⟩ := low
      omega
    · obtain ⟨_qFourteen,_vTen,_eFifteen,_fSeven,_aThirteen,
        _uNine,gNine,_eHigh,_aHigh,_gLow,_uHigh⟩ := middle
      omega
    · obtain ⟨_qFourteen,_vFifteen,_eSeventeen,_fEight,_aThirteen,
        _uFourteen,_gFour,eHigh,aHigh,_gLow⟩ := high
      exact ⟨eHigh,aHigh⟩
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have rows := low.previous
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  have wide : 17≤L := by
    have := original.gap
    have := original.width_bound
    omega
  have jWide : 14≤J := by
    have := rows.fourth.width_step
    omega
  let qq := columnSum e9 J
  let qe := columnSum e6 (L-2)
  let qf := columnSum e7 (L-2)
  let qa := columnSum e8 (L-2)
  have adQ : Admissible J qq := canonical_admissible _ _ _ rows.fourth.earlier
  have adE : Admissible (L-2) qe := canonical_admissible _ _ _ rows.first
  have adF : Admissible (L-2) qf := canonical_admissible _ _ _ rows.second
  have adA : Admissible (L-2) qa := canonical_admissible _ _ _ rows.third
  have qLow7 : DecimalDigits.carry qq 7=1 := by
    change (qq 6+DecimalDigits.carry qq 6)/10=1
    rw [fourteen]
    have := carry_bounded qq J adQ.2.2.1 6 (by omega)
    omega
  have first7 := thirteenFourOriginal[ng_cell] qe (L-2) 7 1 1 12
    adE (by omega) rows.first_mode eLow7 eHigh7.1
    ((rows.first_columns 7 (by omega)).trans twelve)
  have second7 := thirteenFourOriginal[ng_cell] qf (L-2) 7 0 0 (qe 7)
    adF (by omega) rows.second_mode fLow7 fHigh7
    (rows.second_columns 7 (by omega))
  have third7 := thirteenFourOriginal[ng_cell] qa (L-2) 7 1 1 (qf 7)
    adA (by omega) rows.third_mode aLow7 eHigh7.2
    (rows.third_columns 7 (by omega))
  have qReverse7 := (folded_carry_transition qq J 7
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-7=J-8 by omega] at qReverse7
  have qLow8Formula : DecimalDigits.carry qq 8=(qq 7+1)/10 := by
    change (qq 7+DecimalDigits.carry qq 7)/10=(qq 7+1)/10
    rw [qLow7]
  have aGrow7 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 7 (by omega) (by omega)
  change qa 7=(qq 7+DecimalDigits.carry qq 7)%10+
    (qq 6+DecimalDigits.carry qq (J-7))%10 at aGrow7
  rw [qLow7,fourteen] at aGrow7
  have selected7 := fourteenTenEarlier[fourteen_twelve_seventh_ports]
    (qe 7) (qf 7) (qa 7) (qq 7)
    (DecimalDigits.carry qe 8) (DecimalDigits.carry qe (L-2-8))
    (DecimalDigits.carry qf 8) (DecimalDigits.carry qf (L-2-8))
    (DecimalDigits.carry qa 8) (DecimalDigits.carry qa (L-2-8))
    (DecimalDigits.carry qq (J-7)) (DecimalDigits.carry qq (J-8))
    (DecimalDigits.carry qq 8)
    first7 second7 third7 (adQ.2.2.1 7 (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-7) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-8) (by omega))
    qReverse7 qLow8Formula aGrow7
  obtain ⟨_eFifteen,_fSeven,_aThirteen,_eLow8,_eHigh8,_fLow8,_fHigh8,_aLow8,_aHigh8,
    qChoices7⟩ := selected7

  have previous : (qq 7=8 ∧ DecimalDigits.carry qq 8=0) ∨
      (qq 7=17 ∧ DecimalDigits.carry qq 8=1) := by
    rcases qChoices7 with eight | seventeen
    · exact Or.inl ⟨eight.1,eight.2.2⟩
    · exact Or.inr ⟨seventeen.1,seventeen.2.2⟩
  have aEight : qa 8=8 := history.eighth.2.2.1
  have aNinth : qa 9=2 ∨ qa 9=3 ∨ qa 9=4 := by
    rcases history.ninth_inner with six | fifteen | eight | seventeen
    · exact Or.inl six.2.2.2.1
    · exact Or.inr (Or.inr fifteen.2.2.2.1)
    · exact Or.inr (Or.inl eight.2.2.2.1)
    · exact Or.inr (Or.inr seventeen.2.2.2.1)
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at qReverse8
  have qReverse9 := (folded_carry_transition qq J 9
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-9=J-10 by omega] at qReverse9
  have qNextLow : DecimalDigits.carry qq 9=
      (qq 8+DecimalDigits.carry qq 8)/10 := rfl
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  rw [aEight] at aGrow8
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  have choices := ten_q_tenth_choices
    (qq 7) (qq 8) (qq 9)
    (DecimalDigits.carry qq 8) (DecimalDigits.carry qq 9)
    (DecimalDigits.carry qq (J-8)) (DecimalDigits.carry qq (J-9))
    (DecimalDigits.carry qq (J-10)) (qa 9)
    previous (adQ.2.2.1 8 (by omega)) (adQ.2.2.1 9 (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-8) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-9) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-10) (by omega))
    qReverse8 qReverse9 qNextLow aGrow8 aGrow9 aNinth
  have base := history.previous.1.1.1
  obtain ⟨_ee,_ff,_gg,_large,_jroom,_clock,_ggCanonical,_C,
    _wordSix,_cCases,_gPorts,_gWordSeven,_survivors,
    _cFour,_gOne,_qFive,_qLower,_qUpper,_vFive,prefixSeven,_qCases⟩ := base.2.2
  change wordPrefix qq 7=[10,12,18,11,17,17,qq 6] at prefixSeven
  rw [fourteen] at prefixSeven
  have extension : wordPrefix qq 10=wordPrefix qq 7++[qq 7,qq 8,qq 9] := by
    rfl
  refine ⟨history,choices,?_⟩
  change wordPrefix qq 10=[10,12,18,11,17,17,14,qq 7,qq 8,qq 9]
  rw [extension,prefixSeven] <;> rfl

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes.supplied_fourteen_twelve_ten_tenth_prefix

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes
