import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenTerminalTenthHistory
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenHighTenthImpossible
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction
import P196.Actual196NongrowthAdjacency.C01FinalRowLocal
import P196.Actual196FourteenSourceNineReturnSlice05
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The complete original terminal-tenth history is retained FIRST.
The actual q14/eighth-seven neutral branch keeps E=F=A=9 and BOTH ninth arms.
Original PUBLIC growing_source_balance is applied at8 and9 with their true NEXT cuts.
No later return, new width or clock premise, f10 grammar letter, or inverse search.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenSourceHistory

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

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthSevenTerminalTenthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000


macro "fourteenSevenPrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenHighTenthImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenHighTenthImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

structure FourteenSevenSourceTenthHistory (t L m J b j : Nat)
    (d e f g u v e6 e7 e8 e9 : Nat → Nat) : Prop where
  previous : EighthSevenTerminalTenthHistory t L m J b j d e f g u v e6 e7 e8 e9
  source_fourteen : columnSum e9 J 6=14
  source_canonical : Canonical (orbit 196 (((t-5)-3)-1)) e9 J
  source_late : 33≤((t-5)-3)-1
  source_room : 14≤J
  eighth_ports : columnSum e6 (L-2) 8=9 ∧ columnSum e7 (L-2) 8=9 ∧
    columnSum e8 (L-2) 8=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 9=1 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) (L-2-9)=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 9=0 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-9)=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 9=1 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) (L-2-9)=0
  source_seventh_cases :
    (columnSum e9 J 7=8 ∧ DecimalDigits.carry (columnSum e9 J) (J-7)=0 ∧
      DecimalDigits.carry (columnSum e9 J) 8=0) ∨
    (columnSum e9 J 7=17 ∧ DecimalDigits.carry (columnSum e9 J) (J-7)=1 ∧
      DecimalDigits.carry (columnSum e9 J) 8=1)
  source_eighth : columnSum e9 J 8=1+9*DecimalDigits.carry (columnSum e9 J) (J-8)
  source_lower_nine : DecimalDigits.carry (columnSum e9 J) 9=
    DecimalDigits.carry (columnSum e9 J) (J-8)
  ninth_ports :
    (columnSum v (L-2) 9=7 ∧ columnSum e6 (L-2) 9=13 ∧
      columnSum e7 (L-2) 9=16 ∧ columnSum e8 (L-2) 9=7 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) (L-2-10)=0 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) (L-2-10)=1 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-10)=1) ∨
    (columnSum v (L-2) 9=16 ∧ columnSum e6 (L-2) 9=17 ∧
      columnSum e7 (L-2) 9=18 ∧ columnSum e8 (L-2) 9=8 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e6 (L-2)) (L-2-10)=1 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) 10=1 ∧
      DecimalDigits.carry (columnSum e7 (L-2)) (L-2-10)=1 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) 10=0 ∧
      DecimalDigits.carry (columnSum e8 (L-2)) (L-2-10)=1)
  source_ninth : columnSum e9 J 9=(columnSum e8 (L-2) 9-1)+
    9*DecimalDigits.carry (columnSum e9 J) (J-9)
  source_lower_ten : DecimalDigits.carry (columnSum e9 J) 10=
    DecimalDigits.carry (columnSum e9 J) (J-9)
  source_tenth_family : (columnSum e9 J 7=8 ∨ columnSum e9 J 7=17) ∧
    (columnSum e9 J 8=1 ∨ columnSum e9 J 8=10) ∧
    (columnSum e9 J 9=6 ∨ columnSum e9 J 9=7 ∨
      columnSum e9 J 9=15 ∨ columnSum e9 J 9=16)
  source_tenth_word : wordPrefix (columnSum e9 J) 10=
    [10,12,18,11,17,17,14,columnSum e9 J 7,columnSum e9 J 8,columnSum e9 J 9]

theorem supplied_nonfull_B_high_fifth_fourteen_seven_source_tenth_history
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (seven : columnSum f L 8=7)
    (fourteen : columnSum e9 J 6=14) :
    FourteenSevenSourceTenthHistory t L m J b j d e f g u v e6 e7 e8 e9 := by
  have current := supplied_nonfull_B_high_fifth_eighth_seven_terminal_tenth_history
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne seven
  have prior := current.previous
  have forward := prior.1
  have zero : columnSum v (L-2) 8=0 := prior.2.1
  have twelve : columnSum v (L-2) 7=12 := by
    rcases prior.2.2 with low | high
    · omega
    · exact high.2
  have common := forward.previous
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
  have first7 := sevenOriginal[ng_cell] qe (L-2) 7 1 1 12
    adE (by omega) rows.first_mode eLow7 eHigh7.1
    ((rows.first_columns 7 (by omega)).trans twelve)
  have second7 := sevenOriginal[ng_cell] qf (L-2) 7 0 0 (qe 7)
    adF (by omega) rows.second_mode fLow7 fHigh7
    (rows.second_columns 7 (by omega))
  have third7 := sevenOriginal[ng_cell] qa (L-2) 7 1 1 (qf 7)
    adA (by omega) rows.third_mode aLow7 eHigh7.2
    (rows.third_columns 7 (by omega))
  have qReverse7 := (folded_carry_transition qq J 7
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-7=J-8 by omega] at qReverse7
  have qLow8Formula : DecimalDigits.carry qq 8=(qq 7+1)/10 := by
    change (qq 7+DecimalDigits.carry qq 7)/10=(qq 7+1)/10
    rw [qLow7]
  have aGrow7 := sevenGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 7 (by omega) (by omega)
  change qa 7=(qq 7+DecimalDigits.carry qq 7)%10+
    (qq 6+DecimalDigits.carry qq (J-7))%10 at aGrow7
  rw [qLow7,fourteen] at aGrow7
  have selected7 := sevenFourteenShared[fourteen_twelve_seventh_ports]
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
  obtain ⟨_eFifteen,_fSeven,_aThirteen,eLow8,eHigh8,fLow8,fHigh8,aLow8,aHigh8,
    qChoices7⟩ := selected7
  have aGrow8 := sevenGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  have qHigh8Bit := carry_bounded qq J adQ.2.2.1 (J-8) (by omega)
  have qHigh8Cases : DecimalDigits.carry qq (J-8)=0 ∨
      DecimalDigits.carry qq (J-8)=1 := by omega
  have aLower : 7≤qa 8 := by
    rcases qChoices7 with eight | seventeen
    · rcases qHigh8Cases with highZero | highOne
      · rw [eight.1,eight.2.2,highZero] at aGrow8
        change qa 8=qq 8%10+8 at aGrow8
        omega
      · rw [eight.1,eight.2.2,highOne] at aGrow8
        change qa 8=qq 8%10+9 at aGrow8
        omega
    · rcases qHigh8Cases with highZero | highOne
      · rw [seventeen.1,seventeen.2.2,highZero] at aGrow8
        change qa 8=(qq 8+1)%10+7 at aGrow8
        omega
      · rw [seventeen.1,seventeen.2.2,highOne] at aGrow8
        change qa 8=(qq 8+1)%10+8 at aGrow8
        omega
  have first8 := sevenOriginal[ng_cell] qe (L-2) 8 1 1 0
    adE (by omega) rows.first_mode eLow8 eHigh8
    ((rows.first_columns 8 (by omega)).trans zero)
  have second8 := sevenOriginal[ng_cell] qf (L-2) 8 0 1 (qe 8)
    adF (by omega) rows.second_mode fLow8 fHigh8
    (rows.second_columns 8 (by omega))
  have third8 := sevenOriginal[ng_cell] qa (L-2) 8 1 0 (qf 8)
    adA (by omega) rows.third_mode aLow8 aHigh8
    (rows.third_columns 8 (by omega))
  have selected8 := fourteenSevenPrior[fourteen_zero_eighth_ports]
    (qe 8) (qf 8) (qa 8)
    (DecimalDigits.carry qe 9) (DecimalDigits.carry qe (L-2-9))
    (DecimalDigits.carry qf 9) (DecimalDigits.carry qf (L-2-9))
    (DecimalDigits.carry qa 9) (DecimalDigits.carry qa (L-2-9))
    first8 second8 third8 aLower
  obtain ⟨eNine,fNine,aNine,eLow9,eHigh9,fLow9,fHigh9,aLow9,aHigh9⟩ :=
    selected8
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at qReverse8
  have qHigh9Bit := carry_bounded qq J adQ.2.2.1 (J-9) (by omega)
  have qLow8Bit := carry_bounded qq J adQ.2.2.1 8 (by omega)
  have q7Formula : qq 7=8+9*DecimalDigits.carry qq 8 := by
    rcases qChoices7 with eight | seventeen <;> omega
  have qHigh7Low8 :
      DecimalDigits.carry qq (J-7)=DecimalDigits.carry qq 8 := by
    rcases qChoices7 with eight | seventeen <;> omega
  have qPrevious8 : SevenColumn.carry
      (8+9*DecimalDigits.carry qq 8) (DecimalDigits.carry qq (J-8))=
      DecimalDigits.carry qq 8 := by
    change (8+9*DecimalDigits.carry qq 8+DecimalDigits.carry qq (J-8))/10=
      DecimalDigits.carry qq 8
    rw [←q7Formula]
    exact qReverse7.symm.trans qHigh7Low8
  have qEmission8 : 8+1=
      SevenColumn.lowDigit (qq 8) (DecimalDigits.carry qq 8)+
      SevenColumn.lowDigit (8+9*DecimalDigits.carry qq 8)
        (DecimalDigits.carry qq (J-8)) := by
    simpa only [SevenColumn.lowDigit,q7Formula,aNine] using aGrow8
  have qNext8 : SevenColumn.carry (qq 8)
      (DecimalDigits.carry qq (J-9))=DecimalDigits.carry qq (J-8) :=
    qReverse8.symm
  have q8Ports := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    8 1 (DecimalDigits.carry qq 8) (qq 8)
    (DecimalDigits.carry qq (J-8)) (DecimalDigits.carry qq (J-9))
    (by decide) (by decide) (by omega)
    (by have bound := adQ.2.2.1 8 (by omega); omega)
    (by omega) (by omega) qPrevious8 qEmission8 qNext8
  have q8Value : qq 8=1+9*DecimalDigits.carry qq (J-8) := q8Ports.1
  have qLow9Value : DecimalDigits.carry qq 9=DecimalDigits.carry qq (J-8) := by
    change (qq 8+DecimalDigits.carry qq 8)/10=_
    exact q8Ports.2
  have ninthCases :
      (columnSum v (L-2) 9=7 ∧ qe 9=13 ∧ qf 9=16 ∧ qa 9=7 ∧
        DecimalDigits.carry qe 10=1 ∧ DecimalDigits.carry qe (L-2-10)=0 ∧
        DecimalDigits.carry qf 10=1 ∧ DecimalDigits.carry qf (L-2-10)=1 ∧
        DecimalDigits.carry qa 10=0 ∧ DecimalDigits.carry qa (L-2-10)=1) ∨
      (columnSum v (L-2) 9=16 ∧ qe 9=17 ∧ qf 9=18 ∧ qa 9=8 ∧
        DecimalDigits.carry qe 10=1 ∧ DecimalDigits.carry qe (L-2-10)=1 ∧
        DecimalDigits.carry qf 10=1 ∧ DecimalDigits.carry qf (L-2-10)=1 ∧
        DecimalDigits.carry qa 10=0 ∧ DecimalDigits.carry qa (L-2-10)=1) := by
    rcases forward.fifth_ninth_cases with lowV | highV
    · have first9 := sevenOriginal[ng_cell] qe (L-2) 9 1 1 7
        adE (by omega) rows.first_mode eLow9 eHigh9
        ((rows.first_columns 9 (by omega)).trans lowV.2.1)
      obtain ⟨eThirteen,eHigh10,eLow10⟩ := sevenOriginal[ng_old_inverse]
        (qe 9) 1 1 7 (DecimalDigits.carry qe 10) (DecimalDigits.carry qe (L-2-10))
        first9 (by decide) (by decide) (by decide) (by decide)
      change qe 9=13 at eThirteen
      change DecimalDigits.carry qe (L-2-10)=0 at eHigh10
      change DecimalDigits.carry qe 10=1 at eLow10
      have second9 := sevenOriginal[ng_cell] qf (L-2) 9 0 1 13
        adF (by omega) rows.second_mode fLow9 fHigh9
        ((rows.second_columns 9 (by omega)).trans eThirteen)
      obtain ⟨fSixteen,fHigh10,fLow10⟩ := sevenOriginal[ng_old_inverse]
        (qf 9) 0 1 13 (DecimalDigits.carry qf 10) (DecimalDigits.carry qf (L-2-10))
        second9 (by decide) (by decide) (by decide) (by decide)
      change qf 9=16 at fSixteen
      change DecimalDigits.carry qf (L-2-10)=1 at fHigh10
      change DecimalDigits.carry qf 10=1 at fLow10
      have third9 := sevenOriginal[ng_cell] qa (L-2) 9 1 0 16
        adA (by omega) rows.third_mode aLow9 aHigh9
        ((rows.third_columns 9 (by omega)).trans fSixteen)
      obtain ⟨aSeven,aHigh10,aLow10⟩ := sevenOriginal[ng_old_inverse]
        (qa 9) 1 0 16 (DecimalDigits.carry qa 10) (DecimalDigits.carry qa (L-2-10))
        third9 (by decide) (by decide) (by decide) (by decide)
      change qa 9=7 at aSeven
      change DecimalDigits.carry qa (L-2-10)=1 at aHigh10
      change DecimalDigits.carry qa 10=0 at aLow10
      exact Or.inl ⟨lowV.2.1,eThirteen,fSixteen,aSeven,
        eLow10,eHigh10,fLow10,fHigh10,aLow10,aHigh10⟩
    · have first9 := sevenOriginal[ng_cell] qe (L-2) 9 1 1 16
        adE (by omega) rows.first_mode eLow9 eHigh9
        ((rows.first_columns 9 (by omega)).trans highV.1)
      obtain ⟨eSeventeen,eHigh10,eLow10⟩ := sevenOriginal[ng_old_inverse]
        (qe 9) 1 1 16 (DecimalDigits.carry qe 10) (DecimalDigits.carry qe (L-2-10))
        first9 (by decide) (by decide) (by decide) (by decide)
      change qe 9=17 at eSeventeen
      change DecimalDigits.carry qe (L-2-10)=1 at eHigh10
      change DecimalDigits.carry qe 10=1 at eLow10
      have second9 := sevenOriginal[ng_cell] qf (L-2) 9 0 1 17
        adF (by omega) rows.second_mode fLow9 fHigh9
        ((rows.second_columns 9 (by omega)).trans eSeventeen)
      obtain ⟨fEighteen,fHigh10,fLow10⟩ := sevenOriginal[ng_old_inverse]
        (qf 9) 0 1 17 (DecimalDigits.carry qf 10) (DecimalDigits.carry qf (L-2-10))
        second9 (by decide) (by decide) (by decide) (by decide)
      change qf 9=18 at fEighteen
      change DecimalDigits.carry qf (L-2-10)=1 at fHigh10
      change DecimalDigits.carry qf 10=1 at fLow10
      have third9 := sevenOriginal[ng_cell] qa (L-2) 9 1 0 18
        adA (by omega) rows.third_mode aLow9 aHigh9
        ((rows.third_columns 9 (by omega)).trans fEighteen)
      obtain ⟨aEight,aLow10,aHigh10⟩ := fourteenSevenPrior[original_one_zero_eighteen_cell]
        (qa 9) (DecimalDigits.carry qa 10) (DecimalDigits.carry qa (L-2-10)) third9
      exact Or.inr ⟨highV.1,eSeventeen,fEighteen,aEight,
        eLow10,eHigh10,fLow10,fHigh10,aLow10,aHigh10⟩
  have aChoices9 : qa 9=7 ∨ qa 9=8 := by
    rcases ninthCases with lowNine | highNine
    · exact Or.inl lowNine.2.2.2.1
    · exact Or.inr highNine.2.2.2.1
  have aGrow9 := sevenGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  have qReverse9 := (folded_carry_transition qq J 9
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-9=J-10 by omega] at qReverse9
  have qHigh10Bit := carry_bounded qq J adQ.2.2.1 (J-10) (by omega)
  have qLow9Bit := carry_bounded qq J adQ.2.2.1 9 (by omega)
  have q8Formula : qq 8=1+9*DecimalDigits.carry qq 9 := by
    rw [qLow9Value]
    exact q8Value
  have qPrevious9 : SevenColumn.carry
      (1+9*DecimalDigits.carry qq 9) (DecimalDigits.carry qq (J-9))=
      DecimalDigits.carry qq 9 := by
    change (1+9*DecimalDigits.carry qq 9+DecimalDigits.carry qq (J-9))/10=
      DecimalDigits.carry qq 9
    rw [←q8Formula]
    exact qReverse8.symm.trans qLow9Value.symm
  have outputSplit : 1+(qa 9-1)=qa 9 := by
    rcases aChoices9 with sevenA | eightA <;> omega
  have qEmission9 : 1+(qa 9-1)=
      SevenColumn.lowDigit (qq 9) (DecimalDigits.carry qq 9)+
      SevenColumn.lowDigit (1+9*DecimalDigits.carry qq 9)
        (DecimalDigits.carry qq (J-9)) := by
    simpa only [SevenColumn.lowDigit,q8Formula,outputSplit] using aGrow9
  have qNext9 : SevenColumn.carry (qq 9)
      (DecimalDigits.carry qq (J-10))=DecimalDigits.carry qq (J-9) :=
    qReverse9.symm
  have q9Ports := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    1 (qa 9-1) (DecimalDigits.carry qq 9) (qq 9)
    (DecimalDigits.carry qq (J-9)) (DecimalDigits.carry qq (J-10))
    (by rcases aChoices9 with sevenA | eightA <;> omega)
    (by rcases aChoices9 with sevenA | eightA <;> omega)
    (by omega) (by have bound := adQ.2.2.1 9 (by omega); omega)
    (by omega) (by omega) qPrevious9 qEmission9 qNext9
  have q9Value : qq 9=(qa 9-1)+9*DecimalDigits.carry qq (J-9) := q9Ports.1
  have qLow10Value : DecimalDigits.carry qq 10=DecimalDigits.carry qq (J-9) := by
    change (qq 9+DecimalDigits.carry qq 9)/10=_
    exact q9Ports.2
  have sourceChoices : (qq 7=8 ∨ qq 7=17) ∧ (qq 8=1 ∨ qq 8=10) ∧
      (qq 9=6 ∨ qq 9=7 ∨ qq 9=15 ∨ qq 9=16) := by
    refine ⟨?_,?_,?_⟩
    · rcases qChoices7 with eight | seventeen
      · exact Or.inl eight.1
      · exact Or.inr seventeen.1
    · rcases qHigh8Cases with zeroHigh | oneHigh <;> omega
    · have highCases : DecimalDigits.carry qq (J-9)=0 ∨
          DecimalDigits.carry qq (J-9)=1 := by omega
      rcases aChoices9 with sevenA | eightA <;>
        rcases highCases with zeroHigh | oneHigh <;> omega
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
  have word10 : wordPrefix qq 10=[10,12,18,11,17,17,14,qq 7,qq 8,qq 9] := by
    change [qq 0,qq 1,qq 2,qq 3,qq 4,qq 5,qq 6,qq 7,qq 8,qq 9]=_
    rw [q0,q1,q2,q3,q4,q5,fourteen]
  have qLate : 33≤((t-5)-3)-1 := by
    have := original.late
    omega
  exact {
    previous := current
    source_fourteen := fourteen
    source_canonical := rows.fourth.earlier
    source_late := qLate
    source_room := jWide
    eighth_ports := ⟨eNine,fNine,aNine,eLow9,eHigh9,fLow9,fHigh9,aLow9,aHigh9⟩
    source_seventh_cases := qChoices7
    source_eighth := q8Value
    source_lower_nine := qLow9Value
    ninth_ports := ninthCases
    source_ninth := q9Value
    source_lower_ten := qLow10Value
    source_tenth_family := sourceChoices
    source_tenth_word := word10 }

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenSourceHistory.supplied_nonfull_B_high_fifth_fourteen_seven_source_tenth_history

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenSourceHistory
