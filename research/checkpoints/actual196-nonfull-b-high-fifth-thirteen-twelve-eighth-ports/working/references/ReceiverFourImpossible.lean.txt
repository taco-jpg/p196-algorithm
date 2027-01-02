import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The remaining q-sixth-thirteen grammar-four branch is excluded by the SAME
Q-to-A growing map and three original flat rows at indices eight through ten.
Both neutral eighth-column alternatives are retained until their actual joins.
No new room, clock, canonical row, return or reflected carry is supplied.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

macro "thirteenFourOriginal[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "thirteenFourGrowing[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  let owner := `P196.Actual196NongrowthAdjacency.GrowingNineFiniteBoundary
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem thirteen_four_seventh_ports
    (E F A Q el er fl fr al ar qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 12 el er)
    (second : thirteenFourOriginal[NgCell] F 0 0 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+1)/10)
    (qGrow : A=(Q+1)%10+(13+qh)%10) :
    E=5 ∧ F=2 ∧ A=10 ∧ el=0 ∧ er=1 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
    ((Q=6 ∧ qh=0 ∧ qNext=0) ∨ (Q=15 ∧ qh=1 ∧ qNext=1)) := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have eFive : E=5 := by omega
  have fTwo : F=2 := by omega
  have aTen : A=10 := by omega
  have eLowZero : el=0 := by omega
  have eNextOne : er=1 := by omega
  have fLowZero : fl=0 := by omega
  have fNextOne : fr=1 := by omega
  have aLowOne : al=1 := by omega
  have aNextOne : ar=1 := by omega
  have choices : (Q=6 ∧ qh=0 ∧ qNext=0) ∨
      (Q=15 ∧ qh=1 ∧ qNext=1) := by
    have highCases : qh=0 ∨ qh=1 := by omega
    rcases highCases with zero | one
    · rw [zero] at qGrow qReverse
      change A=(Q+1)%10+3 at qGrow
      exact Or.inl ⟨by omega,zero,by omega⟩
    · rw [one] at qGrow qReverse
      change A=(Q+1)%10+4 at qGrow
      exact Or.inr ⟨by omega,one,by omega⟩
  exact ⟨eFive,fTwo,aTen,eLowZero,eNextOne,fLowZero,fNextOne,aLowOne,aNextOne,choices⟩

private theorem thirteen_four_eighth_ports
    (E F A Q Qprev el er fl fr al ar low qh qn qNext : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 9 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (previous : (Qprev=6 ∧ low=0) ∨ (Qprev=15 ∧ low=1))
    (_qBound : Q≤18) (qhBit : qh≤1) (_qnBit : qn≤1)
    (qReverse : qh=(Q+qn)/10)
    (qNextLow : qNext=(Q+low)/10)
    (qGrow : A=(Q+low)%10+(Qprev+qh)%10) :
    E=9 ∧ el=0 ∧ er=1 ∧
    ((F=14 ∧ A=16 ∧ fl=1 ∧ fr=1 ∧ al=1 ∧ ar=1 ∧
        Q=9 ∧ qh=1 ∧ qn=1 ∧ qNext=0) ∨
      (F=9 ∧ A=14 ∧ fl=0 ∧ fr=1 ∧ al=1 ∧ ar=0 ∧
        ((Q=8 ∧ qh=0 ∧ qNext=0) ∨ (Q=17 ∧ qh=1 ∧ qNext=1)))) := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have aUpper : A≤16 := by
    have highCases : qh=0 ∨ qh=1 := by omega
    rcases previous with six | fifteen
    · rw [six.1,six.2] at qGrow
      rcases highCases with zero | one
      · rw [zero] at qGrow
        change A=Q%10+6 at qGrow
        omega
      · rw [one] at qGrow
        change A=Q%10+7 at qGrow
        omega
    · rw [fifteen.1,fifteen.2] at qGrow
      rcases highCases with zero | one
      · rw [zero] at qGrow
        change A=(Q+1)%10+5 at qGrow
        omega
      · rw [one] at qGrow
        change A=(Q+1)%10+6 at qGrow
        omega
  have eNine : E=9 := by omega
  have eLowZero : el=0 := by omega
  have eNextOne : er=1 := by omega
  have fCases : F=14 ∨ F=9 := by omega
  refine ⟨eNine,eLowZero,eNextOne,?_⟩
  rcases fCases with fourteen | nine
  · have aSixteen : A=16 := by omega
    have qState : Q=9 ∧ qh=1 ∧ qn=1 ∧ qNext=0 := by
      have highCases : qh=0 ∨ qh=1 := by omega
      rcases previous with six | fifteen
      · rw [six.1,six.2] at qGrow
        rw [six.2] at qNextLow
        rcases highCases with zero | one
        · rw [zero] at qGrow qReverse
          change A=Q%10+6 at qGrow
          omega
        · rw [one] at qGrow qReverse
          change A=Q%10+7 at qGrow
          exact ⟨by omega,one,by omega,by omega⟩
      · rw [fifteen.1,fifteen.2] at qGrow
        rcases highCases with zero | one
        · rw [zero] at qGrow
          change A=(Q+1)%10+5 at qGrow
          omega
        · rw [one] at qGrow
          change A=(Q+1)%10+6 at qGrow
          omega
    exact Or.inl ⟨fourteen,aSixteen,by omega,by omega,by omega,by omega,qState⟩
  · have aFourteen : A=14 := by omega
    have qState : (Q=8 ∧ qh=0 ∧ qNext=0) ∨
        (Q=17 ∧ qh=1 ∧ qNext=1) := by
      have highCases : qh=0 ∨ qh=1 := by omega
      rcases previous with six | fifteen
      · rw [six.1,six.2] at qGrow
        rw [six.2] at qNextLow
        rcases highCases with zero | one
        · rw [zero] at qGrow qReverse
          change A=Q%10+6 at qGrow
          exact Or.inl ⟨by omega,zero,by omega⟩
        · rw [one] at qGrow qReverse
          change A=Q%10+7 at qGrow
          exact Or.inr ⟨by omega,one,by omega⟩
      · rw [fifteen.1,fifteen.2] at qGrow
        rw [fifteen.2] at qNextLow
        rcases highCases with zero | one
        · rw [zero] at qGrow qReverse
          change A=(Q+1)%10+5 at qGrow
          exact Or.inl ⟨by omega,zero,by omega⟩
        · rw [one] at qGrow qReverse
          change A=(Q+1)%10+6 at qGrow
          exact Or.inr ⟨by omega,one,by omega⟩
    exact Or.inr ⟨nine,aFourteen,by omega,by omega,by omega,by omega,qState⟩

theorem supplied_nonfull_B_high_fifth_thirteen_eighth_four_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13)
    (four : columnSum f L 8=4) : False := by
  have held := supplied_nonfull_B_high_fifth_eighth_four_profile
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne four
  obtain ⟨prior,_uTwo,vNine,_gTwelve,vTwelve,_vLow8,_vHigh8,_vHigh9,
    _uLow9,_vLow9,_gLow9,_gHigh9,_uTen,vZero,_gThree,_fSeven,_uHigh9,
    _vLow10,_gLow10,_gHigh10⟩ := held
  have inner := prior.1.1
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
  have first7 := thirteenFourOriginal[ng_cell] qe (L-2) 7 1 0 12
    adE (by omega) rows.first_mode eLow7 eHigh7.1
    ((rows.first_columns 7 (by omega)).trans vTwelve)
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
  have selected7 := thirteen_four_seventh_ports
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
  obtain ⟨_eFive,_fTwo,_aTen,eLow8,eHigh8,fLow8,fHigh8,aLow8,aHigh8,
    qChoices7⟩ := selected7
  have first8 := thirteenFourOriginal[ng_cell] qe (L-2) 8 0 1 9
    adE (by omega) rows.first_mode eLow8 eHigh8
    ((rows.first_columns 8 (by omega)).trans vNine)
  have second8 := thirteenFourOriginal[ng_cell] qf (L-2) 8 0 1 (qe 8)
    adF (by omega) rows.second_mode fLow8 fHigh8
    (rows.second_columns 8 (by omega))
  have third8 := thirteenFourOriginal[ng_cell] qa (L-2) 8 1 1 (qf 8)
    adA (by omega) rows.third_mode aLow8 aHigh8
    (rows.third_columns 8 (by omega))
  have previous : (qq 7=6 ∧ DecimalDigits.carry qq 8=0) ∨
      (qq 7=15 ∧ DecimalDigits.carry qq 8=1) := by
    rcases qChoices7 with six | fifteen
    · exact Or.inl ⟨six.1,six.2.2⟩
    · exact Or.inr ⟨fifteen.1,fifteen.2.2⟩
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at qReverse8
  have qLow9Formula : DecimalDigits.carry qq 9=
      (qq 8+DecimalDigits.carry qq 8)/10 := by rfl
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  have selected8 := thirteen_four_eighth_ports
    (qe 8) (qf 8) (qa 8) (qq 8) (qq 7)
    (DecimalDigits.carry qe 9) (DecimalDigits.carry qe (L-2-9))
    (DecimalDigits.carry qf 9) (DecimalDigits.carry qf (L-2-9))
    (DecimalDigits.carry qa 9) (DecimalDigits.carry qa (L-2-9))
    (DecimalDigits.carry qq 8) (DecimalDigits.carry qq (J-8))
    (DecimalDigits.carry qq (J-9)) (DecimalDigits.carry qq 9)
    first8 second8 third8 previous (adQ.2.2.1 8 (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-8) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-9) (by omega))
    qReverse8 qLow9Formula aGrow8
  obtain ⟨_eNine,eLow9,eHigh9,choices8⟩ := selected8
  have first9 := thirteenFourOriginal[ng_cell] qe (L-2) 9 0 1 0
    adE (by omega) rows.first_mode eLow9 eHigh9
    ((rows.first_columns 9 (by omega)).trans vZero)
  obtain ⟨_eBound9,_elBit9,erBit9,eLower9,eUpper9,eBalance9⟩ := first9
  have eTen9 : qe 9=10 := by omega
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  rcases choices8 with upper | lower
  · obtain ⟨_fFourteen,_aSixteen,fLow9,fHigh9,aLow9,aHigh9,
      qNine8,_qHigh8,qHigh9,qLow9⟩ := upper
    have second9 := thirteenFourOriginal[ng_cell] qf (L-2) 9 1 1 10
      adF (by omega) rows.second_mode fLow9 fHigh9
      ((rows.second_columns 9 (by omega)).trans eTen9)
    have third9 := thirteenFourOriginal[ng_cell] qa (L-2) 9 1 1 (qf 9)
      adA (by omega) rows.third_mode aLow9 aHigh9
      (rows.third_columns 9 (by omega))
    obtain ⟨_fBound,_flBit,frBit,fLower,fUpper,fBalance⟩ := second9
    obtain ⟨_aBound,_alBit,arBit,aLower,aUpper,aBalance⟩ := third9
    have aSixteen9 : qa 9=16 := by omega
    rw [qNine8,qHigh9,qLow9] at aGrow9
    change qa 9=qq 9%10 at aGrow9
    omega
  · obtain ⟨_fNine,_aFourteen,fLow9,fHigh9,aLow9,aHigh9,qChoices8⟩ := lower
    have second9 := thirteenFourOriginal[ng_cell] qf (L-2) 9 0 1 10
      adF (by omega) rows.second_mode fLow9 fHigh9
      ((rows.second_columns 9 (by omega)).trans eTen9)
    have third9 := thirteenFourOriginal[ng_cell] qa (L-2) 9 1 0 (qf 9)
      adA (by omega) rows.third_mode aLow9 aHigh9
      (rows.third_columns 9 (by omega))
    obtain ⟨_fBound,_flBit,frBit,fLower,fUpper,fBalance⟩ := second9
    obtain ⟨_aBound,_alBit,arBit,aLower,aUpper,aBalance⟩ := third9
    have fFifteen9 : qf 9=15 := by omega
    have aSeven9 : qa 9=7 := by omega
    have fHigh10 : DecimalDigits.carry qf (L-2-10)=0 := by omega
    have aLow10 : DecimalDigits.carry qa 10=0 := by omega
    have aHigh10 : DecimalDigits.carry qa (L-2-10)=0 := by omega
    have qHigh9Bit := carry_bounded qq J adQ.2.2.1 (J-9) (by omega)
    have qSeventeen8 : qq 8=17 ∧ DecimalDigits.carry qq 9=1 := by
      rcases qChoices8 with eight | seventeen
      · rw [eight.1,eight.2.2] at aGrow9
        have delay : (8+DecimalDigits.carry qq (J-9))%10=
            8+DecimalDigits.carry qq (J-9) :=
          Nat.mod_eq_of_lt (by omega)
        rw [delay] at aGrow9
        omega
      · exact ⟨seventeen.1,seventeen.2.2⟩
    rw [qSeventeen8.1,qSeventeen8.2] at aGrow9
    have qHigh9 : DecimalDigits.carry qq (J-9)=0 := by
      have highCases : DecimalDigits.carry qq (J-9)=0 ∨
          DecimalDigits.carry qq (J-9)=1 := by omega
      rcases highCases with zero | one
      · exact zero
      · rw [one] at aGrow9
        change qa 9=(qq 9+1)%10+8 at aGrow9
        omega
    rw [qHigh9] at aGrow9
    change qa 9=(qq 9+1)%10+7 at aGrow9
    have qReverse9 := (folded_carry_transition qq J 9
      (by omega) adQ.2.2.2.1).2
    rw [qHigh9,show J-1-9=J-10 by omega] at qReverse9
    have qNine9 : qq 9=9 := by omega
    have qHigh10 : DecimalDigits.carry qq (J-10)=0 := by omega
    have qLow10 : DecimalDigits.carry qq 10=1 := by
      change (qq 9+DecimalDigits.carry qq 9)/10=1
      rw [qNine9,qSeventeen8.2]
    have aGrow10 := thirteenFourGrowing[growing_row]
      J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
      rows.fourth.columns 10 (by omega) (by omega)
    change qa 10=(qq 10+DecimalDigits.carry qq 10)%10+
      (qq 9+DecimalDigits.carry qq (J-10))%10 at aGrow10
    rw [qNine9,qHigh10,qLow10] at aGrow10
    change qa 10=(qq 10+1)%10+9 at aGrow10
    have aUpper10 : qa 10≤9 := by
      have reverse := (folded_carry_transition qa (L-2) 10
        (by omega) adA.2.2.2.1).2
      rw [aHigh10] at reverse
      omega
    have aNine10 : qa 10=9 := by omega
    have fUpper10 : qf 10≤9 := by
      have reverse := (folded_carry_transition qf (L-2) 10
        (by omega) adF.2.2.2.1).2
      rw [fHigh10] at reverse
      omega
    have third10 := thirteenFourOriginal[ng_cell] qa (L-2) 10 0 0 (qf 10)
      adA (by omega) rows.third_mode aLow10 aHigh10
      (rows.third_columns 10 (by omega))
    obtain ⟨_aBound10,_alBit10,arBit10,aLower10,aHighNext10,aBalance10⟩ :=
      third10
    omega


theorem supplied_nonfull_B_high_fifth_eighth_four_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (four : columnSum f L 8=4) : False := by
  have reduced := supplied_nonfull_B_high_fifth_eighth_four_source_thirteen
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  exact supplied_nonfull_B_high_fifth_thirteen_eighth_four_impossible
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne (reduced.2 four).1 four

theorem supplied_nonfull_B_high_fifth_eighth_seven_or_nine
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1) :
    (((((NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    ∃ ee ff gg,
      LargeEighteenEarlier ((t-5)-4) J 1 1 17 9 11 e9 ee ff gg ∧
      7≤J ∧ 98≤(((t-5)-4)-2)-1 ∧
      Canonical (orbit 196 ((((t-5)-4)-2)-1)) gg J ∧
      ∃ C, wordPrefix (columnSum gg J) 6=[1,6,9,11,9,C] ∧
        (C=2 ∨ C=3 ∨ C=4 ∨ C=9) ∧
        (((C=2 ∨ C=3) ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=1 ∧ 9≤columnSum gg J 6 ∧
            (columnSum gg J 6=9 ∨ 14≤columnSum gg J 6)) ∨
          (C=4 ∧ DecimalDigits.carry (columnSum gg J) 6=0 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤2) ∨
          (C=9 ∧ DecimalDigits.carry (columnSum gg J) 6=1 ∧
            DecimalDigits.carry (columnSum gg J) (J-6)=0 ∧ columnSum gg J 6≤1)) ∧
        wordPrefix (columnSum gg J) 7=[1,6,9,11,9,C,columnSum gg J 6] ∧
        (((C=2 ∨ C=3) ∧ columnSum gg J 6=9) ∨
          (C=4 ∧ (columnSum gg J 6=1 ∨ columnSum gg J 6=2))) ∧
        C=4 ∧ columnSum gg J 6=1 ∧
        columnSum e9 J 5=17 ∧ 12≤columnSum e9 J 6 ∧ columnSum e9 J 6≤15 ∧
        columnSum v (L-2) 5=17 ∧
        wordPrefix (columnSum e9 J) 7=[10,12,18,11,17,17,columnSum e9 J 6] ∧
        (columnSum e9 J 6=13 ∨ columnSum e9 J 6=14)) ∧
    columnSum f L 6=9 ∧
    DecimalDigits.carry (columnSum e6 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) 7=0 ∧
    DecimalDigits.carry (columnSum e8 (L-2)) 7=1 ∧
    DecimalDigits.carry (columnSum e7 (L-2)) (L-2-7)=0 ∧
    DecimalDigits.carry (columnSum g L) (L-7)=0 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6 ∧
        columnSum e6 (L-2) 6=13 ∧ columnSum e7 (L-2) 6=6 ∧
        columnSum e8 (L-2) 6=12 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=10 ∧
        columnSum e6 (L-2) 6=15 ∧ columnSum e7 (L-2) 6=7 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=9 ∧
        columnSum g L 6=9 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum g L) 7=1 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=1) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15 ∧
        columnSum e6 (L-2) 6=17 ∧ columnSum e7 (L-2) 6=8 ∧
        columnSum e8 (L-2) 6=13 ∧ columnSum u (L-1) 6=14 ∧
        columnSum g L 6=4 ∧
        DecimalDigits.carry (columnSum e6 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum e8 (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum g L) 7=0))) ∧
    columnSum u (L-1) 6=14 ∧ columnSum g L 6=4 ∧
    ((columnSum e9 J 6=13 ∧ columnSum v (L-2) 6=6) ∨
      (columnSum e9 J 6=14 ∧ columnSum v (L-2) 6=15))) ∧
    (NonfullBSixthHistory t L m d e f g u v ∧
    columnSum v (L-2) 4=
      1+9*DecimalDigits.carry (columnSum v (L-2)) (L-2-4) ∧
    5≤m ∧ 19≤L ∧
    ∃ n z, m=n+5 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::z ∧
      ((columnSum f L 7=4 ∧ (columnSum f L 8=4 ∨ columnSum f L 8=7)) ∨
        (columnSum f L 7=7 ∧ columnSum f L 8=2) ∨ columnSum f L 7=9)) ∧
    columnSum u (L-1) 7=9 ∧ columnSum g L 7=4 ∧ columnSum f L 7=9 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-7)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) (L-1-8)=0 ∧
    DecimalDigits.carry (columnSum u (L-1)) 8=1 ∧
    DecimalDigits.carry (columnSum g L) 8=0 ∧
    DecimalDigits.carry (columnSum g L) (L-8)=1 ∧
    ((columnSum v (L-2) 7=3 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=0 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=0) ∨
      (columnSum v (L-2) 7=12 ∧
        DecimalDigits.carry (columnSum v (L-2)) (L-2-7)=1 ∧
        DecimalDigits.carry (columnSum v (L-2)) 8=1)) ∧
    6≤m ∧ 21≤L ∧
    ∃ n z, m=n+6 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::z ∧
      ((columnSum f L 8=4 ∧ (columnSum f L 9=4 ∨ columnSum f L 9=7)) ∨
        (columnSum f L 8=7 ∧ columnSum f L 9=2) ∨ columnSum f L 8=9)) ∧
    (columnSum e9 J 6=14 → columnSum v (L-2) 7=12)) ∧
    (columnSum f L 8=7 ∨ columnSum f L 8=9) := by
  have prior := supplied_nonfull_B_high_fifth_fourteen_seventh_twelve
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  have commonCopy := prior.1
  obtain ⟨_old,_tail,_uSevenNine,_gSevenFour,_fSevenNine,_uHigh7,_uHigh8,_uLow8,
    _gLow8,_gHigh8,_vCases,_gapSix,_wide,_n,_z,_length,_member,_word,following⟩ :=
    commonCopy
  refine ⟨prior,?_⟩
  rcases following with four | seven | nine
  · exact False.elim (supplied_nonfull_B_high_fifth_eighth_four_impossible
      t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne four.1)
  · exact Or.inl seven.1
  · exact Or.inr nine

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_thirteen_eighth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_four_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible.supplied_nonfull_B_high_fifth_eighth_seven_or_nine

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible
