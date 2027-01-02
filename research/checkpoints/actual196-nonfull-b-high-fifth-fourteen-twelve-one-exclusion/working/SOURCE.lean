import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Exclude the exact q6=14, V7=12, V8=1 source subcase using its original
Q-to-A growth and the same three flat rows through column nine.
No outer eighth letter, extra room, or independent carry is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible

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

private theorem fourteen_twelve_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 12 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(14+qh)%10) :
    E=15 ∧ F=7 ∧ A=13 ∧ el=1 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=0 ∧
    ((Q=8 ∧ qh=0 ∧ qNext=0) ∨ (Q=17 ∧ qh=1 ∧ qNext=1)) := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have eFifteen : E=15 := by omega
  have fSeven : F=7 := by omega
  have aThirteen : A=13 := by omega
  have eLowOne : el=1 := by omega
  have eNextOne : er=1 := by omega
  have fLowZero : fl=0 := by omega
  have fNextOne : fr=1 := by omega
  have aLowOne : al=1 := by omega
  have aNextZero : ar=0 := by omega
  have choices : (Q=8 ∧ qh=0 ∧ qNext=0) ∨
      (Q=17 ∧ qh=1 ∧ qNext=1) := by
    have highCases : qh=0 ∨ qh=1 := by omega
    rcases highCases with zero | one
    · rw [zero] at qGrow qReverse
      change A=(Q+1)%10+4 at qGrow
      exact Or.inl ⟨by omega,zero,by omega⟩
    · rw [one] at qGrow qReverse
      change A=(Q+1)%10+5 at qGrow
      exact Or.inr ⟨by omega,one,by omega⟩
  exact ⟨eFifteen,fSeven,aThirteen,eLowOne,eNextOne,fLowZero,fNextOne,aLowOne,aNextZero,choices⟩

private theorem fourteen_twelve_one_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 1 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar) :
    E=10 ∧ F=15 ∧ A=7 ∧ el=1 ∧ er=0 ∧ fl=1 ∧ fr=0 ∧ al=0 ∧ ar=0 := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem fourteen_twelve_seven_source_ports
    (Q7 Q8 low8 high7 high8 high9 : Nat)
    (choices : (Q7=8 ∧ high7=0 ∧ low8=0) ∨
      (Q7=17 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 7=(Q8+low8)%10+(Q7+high8)%10) :
    Q7=17 ∧ Q8=9 ∧ low8=1 ∧ high8=0 ∧ high9=0 := by
  have hCases : high8=0 ∨ high8=1 := by omega
  rcases choices with eight | seventeen
  · rcases hCases with zero | one
    · rw [eight.1,eight.2.2,zero] at growth8
      change 7=Q8%10+8 at growth8
      omega
    · rw [eight.1,eight.2.2,one] at growth8
      change 7=Q8%10+9 at growth8
      omega
  · rcases hCases with zero | one
    · rw [seventeen.1,seventeen.2.2,zero] at growth8
      change 7=(Q8+1)%10+7 at growth8
      exact ⟨seventeen.1,by omega,seventeen.2.2,zero,by omega⟩
    · rw [seventeen.1,seventeen.2.2,one] at growth8
      change 7=(Q8+1)%10+8 at growth8
      omega

theorem supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14) (twelve : columnSum v (L-2) 7=12)
    (one : columnSum v (L-2) 8=1) : False := by
  have common := supplied_nonfull_B_high_fifth_seventh_forward_history
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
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
  have selected7 := fourteen_twelve_seventh_ports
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
  have first8 := thirteenFourOriginal[ng_cell] qe (L-2) 8 1 1 1
    adE (by omega) rows.first_mode eLow8 eHigh8
    ((rows.first_columns 8 (by omega)).trans one)
  have second8 := thirteenFourOriginal[ng_cell] qf (L-2) 8 0 1 (qe 8)
    adF (by omega) rows.second_mode fLow8 fHigh8
    (rows.second_columns 8 (by omega))
  have third8 := thirteenFourOriginal[ng_cell] qa (L-2) 8 1 0 (qf 8)
    adA (by omega) rows.third_mode aLow8 aHigh8
    (rows.third_columns 8 (by omega))
  have selected8 := fourteen_twelve_one_eighth_ports
    (qe 8) (qf 8) (qa 8)
    (DecimalDigits.carry qe 9) (DecimalDigits.carry qe (L-2-9))
    (DecimalDigits.carry qf 9) (DecimalDigits.carry qf (L-2-9))
    (DecimalDigits.carry qa 9) (DecimalDigits.carry qa (L-2-9))
    first8 second8 third8
  obtain ⟨_eTen,_fFifteen,aSeven,_eLow9,_eHigh9,_fLow9,fHigh9,
    aLow9,aHigh9⟩ := selected8
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  rw [aSeven] at aGrow8
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at qReverse8
  have selectedQ := fourteen_twelve_seven_source_ports
    (qq 7) (qq 8) (DecimalDigits.carry qq 8)
    (DecimalDigits.carry qq (J-7)) (DecimalDigits.carry qq (J-8))
    (DecimalDigits.carry qq (J-9))
    qChoices7 (adQ.2.2.1 8 (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-8) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-9) (by omega))
    qReverse8 aGrow8
  obtain ⟨_qSeventeen,qNine,qLow8,_qHigh8,qHigh9⟩ := selectedQ
  have qLow9 : DecimalDigits.carry qq 9=1 := by
    change (qq 8+DecimalDigits.carry qq 8)/10=1
    rw [qNine,qLow8]
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  rw [qLow9,qNine,qHigh9] at aGrow9
  have aLower : 9≤qa 9 := by omega
  have third9 := thirteenFourOriginal[ng_cell] qa (L-2) 9 0 0 (qf 9)
    adA (by omega) rows.third_mode aLow9 aHigh9
    (rows.third_columns 9 (by omega))
  have fReverse9 := (folded_carry_transition qf (L-2) 9
    (by omega) adF.2.2.2.1).2
  rw [fHigh9,show L-2-1-9=L-2-10 by omega] at fReverse9
  have fNextBit := carry_bounded qf (L-2) adF.2.2.1 (L-2-10) (by omega)
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third9
  omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_one_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
