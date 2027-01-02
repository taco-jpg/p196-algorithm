import P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The original eighth-seven history selects the SAME q13/V7three/V8zero rows.
The original fourteen-position source-growth helper and original growing balance
retain both Q8nine and Q8eighteen, all true ninth reverse cuts, and the actual Q epoch.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "sevenThirteenEarlier[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "sevenThirteenOne[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "sevenThirteenBalance[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneGrowingRestriction
  let owner := `Actual196BSecondNongrowingRootOneGrowingRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_nonfull_B_high_fifth_thirteen_seven_source_family
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7)
    (thirteen : columnSum e9 J 6=13) :
    (EighthSevenForwardHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
      columnSum v (L-2) 8=0 ∧
      ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 7=3) ∨
        (columnSum e9 J 6=14 ∧ columnSum v (L-2) 7=12))) ∧
    (((columnSum e9 J 7=5 ∧ columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=1 ∨ columnSum e9 J 9=2)) ∨
      ((columnSum e9 J 7=5 ∨ columnSum e9 J 7=14) ∧
        columnSum e9 J 8=18 ∧
        (columnSum e9 J 9=1 ∨ columnSum e9 J 9=2 ∨
          columnSum e9 J 9=10 ∨ columnSum e9 J 9=11)))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,13,columnSum e9 J 7,columnSum e9 J 8,columnSum e9 J 9] ∧
    Canonical (orbit 196 (((t-5)-3)-1)) e9 J ∧
    33≤((t-5)-3)-1 := by
  have prior := supplied_nonfull_B_high_fifth_eighth_seven_fifth_zero
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne seven
  have forward := prior.1
  have zero : columnSum v (L-2) 8=0 := prior.2.1
  have three : columnSum v (L-2) 7=3 := by
    rcases prior.2.2 with low | high
    · exact low.2
    · omega
  have common := forward.previous
  have inner := common.1
  obtain ⟨correlated,_uFourteen,_gFour,_selected⟩ := inner
  obtain ⟨_base,_fSixNine,eLow7,fLow7,aLow7,fHigh7,_gHigh7,profiles⟩ :=
    correlated
  have eHigh7 : DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 := by
    rcases profiles with low | middle | high
    · obtain ⟨_qThirteen,_vSix,_eThirteen,_fSix,_aTwelve,
        _uFourteen,_gFour,eHigh,aHigh,_gLow⟩ := low
      exact ⟨eHigh,aHigh⟩
    · omega
    · omega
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
    rw [thirteen]
    have := carry_bounded qq J adQ.2.2.1 6 (by omega)
    omega
  have first7 := thirteenFourOriginal[ng_cell] qe (L-2) 7 1 0 3
    adE (by omega) rows.first_mode eLow7 eHigh7.1
    ((rows.first_columns 7 (by omega)).trans three)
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
  rw [qLow7,thirteen] at aGrow7
  have selected7 := sevenThirteenEarlier[thirteen_three_seventh_ports]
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
  obtain ⟨_eOne,_fZero,_aNine,eLow8,eHigh8,fLow8,fHigh8,aLow8,aHigh8,
    qChoices7⟩ := selected7
  have first8 := thirteenFourOriginal[ng_cell] qe (L-2) 8 0 0 0
    adE (by omega) rows.first_mode eLow8 eHigh8
    ((rows.first_columns 8 (by omega)).trans zero)
  obtain ⟨eZero,eLow9,eHigh9⟩ := thirteenFourOriginal[ng_zero_zero_zero]
    (qe 8) (DecimalDigits.carry qe 9) (DecimalDigits.carry qe (L-2-9)) first8
  have second8 := thirteenFourOriginal[ng_cell] qf (L-2) 8 0 1 0
    adF (by omega) rows.second_mode fLow8 fHigh8
    ((rows.second_columns 8 (by omega)).trans eZero)
  obtain ⟨fTen,fLow9,fHigh9⟩ := thirteenFourOriginal[ng_zero_one_zero]
    (qf 8) (DecimalDigits.carry qf 9) (DecimalDigits.carry qf (L-2-9)) second8
  have third8 := thirteenFourOriginal[ng_cell] qa (L-2) 8 1 1 10
    adA (by omega) rows.third_mode aLow8 aHigh8
    ((rows.third_columns 8 (by omega)).trans fTen)
  obtain ⟨aFourteen,aHigh9,aLow9⟩ := thirteenFourOriginal[ng_old_inverse]
    (qa 8) 1 1 10 (DecimalDigits.carry qa 9) (DecimalDigits.carry qa (L-2-9))
    third8 (by decide) (by decide) (by decide) (by decide)
  change qa 8=14 at aFourteen
  change DecimalDigits.carry qa (L-2-9)=1 at aHigh9
  change DecimalDigits.carry qa 9=1 at aLow9
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  rw [aFourteen] at aGrow8
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at qReverse8
  have qLow9Formula : DecimalDigits.carry qq 9=
      (qq 8+DecimalDigits.carry qq 8)/10 := by
    rfl
  have qHigh8Bit := carry_bounded qq J adQ.2.2.1 (J-8) (by omega)
  have qHigh9Bit := carry_bounded qq J adQ.2.2.1 (J-9) (by omega)
  have selectedQ8 := sevenThirteenOne[thirteen_three_one_source_ports]
    (qq 7) (qq 8) (DecimalDigits.carry qq 8)
    (DecimalDigits.carry qq (J-7)) (DecimalDigits.carry qq (J-8))
    (DecimalDigits.carry qq (J-9)) (DecimalDigits.carry qq 9)
    qChoices7 (adQ.2.2.1 8 (by omega)) qHigh8Bit qHigh9Bit
    qReverse8 aGrow8 qLow9Formula
  have aChoices9 : qa 9=10 ∨ qa 9=11 := by
    rcases forward.fifth_ninth_cases with lowV | highV
    · have first9 := thirteenFourOriginal[ng_cell] qe (L-2) 9 0 0 7
        adE (by omega) rows.first_mode eLow9 eHigh9
        ((rows.first_columns 9 (by omega)).trans lowV.2.1)
      obtain ⟨eThree,_eHigh10,_eLow10⟩ := thirteenFourOriginal[ng_old_inverse]
        (qe 9) 0 0 7 (DecimalDigits.carry qe 10) (DecimalDigits.carry qe (L-2-10))
        first9 (by decide) (by decide) (by decide) (by decide)
      change qe 9=3 at eThree
      have second9 := thirteenFourOriginal[ng_cell] qf (L-2) 9 1 0 3
        adF (by omega) rows.second_mode fLow9 fHigh9
        ((rows.second_columns 9 (by omega)).trans eThree)
      obtain ⟨fOne,_fHigh10,_fLow10⟩ := thirteenFourOriginal[ng_old_inverse]
        (qf 9) 1 0 3 (DecimalDigits.carry qf 10) (DecimalDigits.carry qf (L-2-10))
        second9 (by decide) (by decide) (by decide) (by decide)
      change qf 9=1 at fOne
      have third9 := thirteenFourOriginal[ng_cell] qa (L-2) 9 1 1 1
        adA (by omega) rows.third_mode aLow9 aHigh9
        ((rows.third_columns 9 (by omega)).trans fOne)
      obtain ⟨aTen,_aHigh10,_aLow10⟩ := thirteenFourOriginal[ng_old_inverse]
        (qa 9) 1 1 1 (DecimalDigits.carry qa 10) (DecimalDigits.carry qa (L-2-10))
        third9 (by decide) (by decide) (by decide) (by decide)
      exact Or.inl (by simpa using aTen)
    · have first9 := thirteenFourOriginal[ng_cell] qe (L-2) 9 0 0 16
        adE (by omega) rows.first_mode eLow9 eHigh9
        ((rows.first_columns 9 (by omega)).trans highV.1)
      obtain ⟨eEight,_eHigh10,_eLow10⟩ := thirteenFourOriginal[ng_old_inverse]
        (qe 9) 0 0 16 (DecimalDigits.carry qe 10) (DecimalDigits.carry qe (L-2-10))
        first9 (by decide) (by decide) (by decide) (by decide)
      change qe 9=8 at eEight
      have second9 := thirteenFourOriginal[ng_cell] qf (L-2) 9 1 0 8
        adF (by omega) rows.second_mode fLow9 fHigh9
        ((rows.second_columns 9 (by omega)).trans eEight)
      obtain ⟨fThree,_fHigh10,_fLow10⟩ := thirteenFourOriginal[ng_old_inverse]
        (qf 9) 1 0 8 (DecimalDigits.carry qf 10) (DecimalDigits.carry qf (L-2-10))
        second9 (by decide) (by decide) (by decide) (by decide)
      change qf 9=3 at fThree
      have third9 := thirteenFourOriginal[ng_cell] qa (L-2) 9 1 1 3
        adA (by omega) rows.third_mode aLow9 aHigh9
        ((rows.third_columns 9 (by omega)).trans fThree)
      obtain ⟨aEleven,_aHigh10,_aLow10⟩ := thirteenFourOriginal[ng_old_inverse]
        (qa 9) 1 1 3 (DecimalDigits.carry qa 10) (DecimalDigits.carry qa (L-2-10))
        third9 (by decide) (by decide) (by decide) (by decide)
      exact Or.inr (by simpa using aEleven)
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  have qReverse9 := (folded_carry_transition qq J 9
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-9=J-10 by omega] at qReverse9
  have qHigh10Bit := carry_bounded qq J adQ.2.2.1 (J-10) (by omega)
  have qLow9Bit := carry_bounded qq J adQ.2.2.1 9 (by omega)
  have q8Formula : qq 8=9+9*DecimalDigits.carry qq 9 := by
    rcases selectedQ8 with small | large <;> omega
  have qHigh8Low9 :
      DecimalDigits.carry qq (J-8)=DecimalDigits.carry qq 9 := by
    rcases selectedQ8 with small | large <;> omega
  have qPreviousCarry : SevenColumn.carry
      (9+9*DecimalDigits.carry qq 9) (DecimalDigits.carry qq (J-9))=
      DecimalDigits.carry qq 9 := by
    change (9+9*DecimalDigits.carry qq 9+DecimalDigits.carry qq (J-9))/10=
      DecimalDigits.carry qq 9
    rw [←q8Formula]
    exact qReverse8.symm.trans qHigh8Low9
  have outputSplit : 9+(qa 9-9)=qa 9 := by
    rcases aChoices9 with ten | eleven <;> omega
  have qEmission : 9+(qa 9-9)=
      SevenColumn.lowDigit (qq 9) (DecimalDigits.carry qq 9)+
      SevenColumn.lowDigit (9+9*DecimalDigits.carry qq 9)
        (DecimalDigits.carry qq (J-9)) := by
    simpa only [SevenColumn.lowDigit,q8Formula,outputSplit] using aGrow9
  have qNextCarry : SevenColumn.carry (qq 9)
      (DecimalDigits.carry qq (J-10))=DecimalDigits.carry qq (J-9) :=
    qReverse9.symm
  have q9Ports := sevenThirteenBalance[growing_source_balance]
    9 (qa 9-9) (DecimalDigits.carry qq 9) (qq 9)
    (DecimalDigits.carry qq (J-9)) (DecimalDigits.carry qq (J-10))
    (by rcases aChoices9 with ten | eleven <;> omega)
    (by rcases aChoices9 with ten | eleven <;> omega)
    (by omega) (by have bound := adQ.2.2.1 9 (by omega); omega)
    (by omega) (by omega) qPreviousCarry qEmission qNextCarry
  have q9Value : qq 9=(qa 9-9)+9*DecimalDigits.carry qq (J-9) :=
    q9Ports.1
  have sourceChoices :
      (qq 7=5 ∧ qq 8=9 ∧ (qq 9=1 ∨ qq 9=2)) ∨
      ((qq 7=5 ∨ qq 7=14) ∧ qq 8=18 ∧
        (qq 9=1 ∨ qq 9=2 ∨ qq 9=10 ∨ qq 9=11)) := by
    rcases selectedQ8 with small | large
    · obtain ⟨qFive,qNine,_qLowNine,qHighNine⟩ := small
      refine Or.inl ⟨qFive,qNine,?_⟩
      rcases aChoices9 with ten | eleven <;> omega
    · obtain ⟨qSeven,qEighteen,_qLowNine⟩ := large
      refine Or.inr ⟨qSeven,qEighteen,?_⟩
      have highCases : DecimalDigits.carry qq (J-9)=0 ∨
          DecimalDigits.carry qq (J-9)=1 := by omega
      rcases aChoices9 with ten | eleven <;>
        rcases highCases with zero | one <;> omega
  obtain ⟨_sixthHeld,_earlierHeld,ee,ff,gg,_held,_roomJ,_late,_canG,
    C,_word6,_choicesC,_ports,_word7,_survivors,_cFour,_gOne,_qSeventeen,
    _qLower,_qUpper,_vSeventeen,prefix7⟩ :=
    P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction.supplied_nonfull_B_high_fifth_source_sixth_restriction
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne
  have q0 : qq 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) prefix7
  have q1 : qq 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) prefix7
  have q2 : qq 2=18 := congrArg (fun xs : List Nat => xs.getD 2 0) prefix7
  have q3 : qq 3=11 := congrArg (fun xs : List Nat => xs.getD 3 0) prefix7
  have q4 : qq 4=17 := congrArg (fun xs : List Nat => xs.getD 4 0) prefix7
  have q5 : qq 5=17 := congrArg (fun xs : List Nat => xs.getD 5 0) prefix7
  have word10 : wordPrefix qq 10=[10,12,18,11,17,17,13,qq 7,qq 8,qq 9] := by
    change [qq 0,qq 1,qq 2,qq 3,qq 4,qq 5,qq 6,qq 7,qq 8,qq 9]=_
    rw [q0,q1,q2,q3,q4,q5,thirteen]
  have qLate : 33≤((t-5)-3)-1 := by
    have := original.late
    omega
  exact ⟨prior,sourceChoices,word10,rows.fourth.earlier,qLate⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_source_family

theorem supplied_nonfull_B_high_fifth_thirteen_seven_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7)
    (thirteen : columnSum e9 J 6=13) : False := by
  obtain ⟨_prior,choice,word,canonical,late⟩ :=
    supplied_nonfull_B_high_fifth_thirteen_seven_source_family
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne seven thirteen
  exact
    P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible
      (((t-5)-3)-1) J
      (columnSum e9 J 7) (columnSum e9 J 8) (columnSum e9 J 9)
      e9 late canonical choice word

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible.supplied_nonfull_B_high_fifth_thirteen_seven_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible
