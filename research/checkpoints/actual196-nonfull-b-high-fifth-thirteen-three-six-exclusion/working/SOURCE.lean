import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
import P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Exclude the exact q6=13, V7=3, V8=6 source subcase through its SAME
canonical ten-column Q prefix and the complete original rank3 certificate.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible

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
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSourceSixthRestriction
open P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry

macro "thirteenSixEarlier[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem thirteen_three_six_ninth_choice
    (Q E F A V U G T el er fl fr al ar gl gr vh vn un qn : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar)
    (outer : thirteenFourOriginal[NgCell] G 0 1 T gl gr)
    (vhBit : vh≤1) (vnBit : vn≤1) (unBit : un≤1) (qnBit : qn≤1)
    (vReverse : vh=(V+vn)/10)
    (uReverse : 0=(U+un)/10)
    (qReverse : 1=(Q+qn)/10)
    (qGrow : A=Q%10)
    (vGrow : U=V%10+(6+vh)%10)
    (uGrow : G=(U+1)%10+9)
    (letters : T=4 ∨ T=7 ∨ T=9) : Q=14 ∨ Q=15 := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  obtain ⟨_gBound,_glBit,grBit,gLow,gHigh,gBalance⟩ := outer
  have vhSmall : 6+vh<10 := by omega
  rw [Nat.mod_eq_of_lt vhSmall] at vGrow
  have uLower : 6≤U := by omega
  have uNine : U=9 := by
    rcases letters with four | seven | nine <;> omega
  have vChoices : V=3 ∨ V=12 := by
    have highCases : vh=0 ∨ vh=1 := by omega
    rcases highCases with zero | one
    · rw [zero] at vGrow vReverse
      exact Or.inl (by omega)
    · rw [one] at vGrow vReverse
      exact Or.inr (by omega)
  rcases vChoices with three | twelve <;> omega

theorem supplied_nonfull_B_high_fifth_thirteen_three_six_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (six : columnSum v (L-2) 8=6) : False := by
  have common := supplied_nonfull_B_high_fifth_seventh_forward_history
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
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
  have selected7 := thirteenSixEarlier[thirteen_three_seventh_ports]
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
  let qv := columnSum v (L-2)
  let qu := columnSum u (L-1)
  let qg := columnSum g L
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  obtain ⟨_prior,_tail,uSevenNine,_gSevenFour,_fSevenNine,_uHigh7,
    uHigh8,uLow8,gLow8,gHigh8,vCases,_gapSix,_wider,
    _n,_z,_length,_member,_word,_following⟩ := common
  have vLow8 : DecimalDigits.carry qv 8=0 := by
    rcases vCases with low | high
    · exact low.2.2
    · omega
  have vReverse8 := (folded_carry_transition qv (L-2) 8
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-8=L-2-9 by omega] at vReverse8
  have vNext8Bit := carry_bounded qv (L-2) adV.2.2.1 (L-2-9) (by omega)
  have vHigh8 : DecimalDigits.carry qv (L-2-8)=0 := by
    rw [six] at vReverse8
    omega
  have vGrow8 := thirteenFourGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 8 (by omega) (by omega)
  change qu 8=(qv 8+DecimalDigits.carry qv 8)%10+
    (qv 7+DecimalDigits.carry qv (L-2-8))%10 at vGrow8
  rw [six,vLow8,three,vHigh8] at vGrow8
  have uNine : qu 8=9 := by omega
  have uReverse8 := (folded_carry_transition qu (L-1) 8
    (by omega) adU.2.2.2.1).2
  rw [uHigh8,uNine,show L-1-1-8=L-1-9 by omega] at uReverse8
  have uNext8Bit := carry_bounded qu (L-1) adU.2.2.1 (L-1-9) (by omega)
  have uHigh9 : DecimalDigits.carry qu (L-1-9)=0 := by omega
  have uGrow8 := thirteenFourGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 8 (by omega) (by omega)
  change qg 8=(qu 8+DecimalDigits.carry qu 8)%10+
    (qu 7+DecimalDigits.carry qu (L-1-8))%10 at uGrow8
  rw [uNine,uLow8,uSevenNine,uHigh8] at uGrow8
  have gNine : qg 8=9 := by omega
  have outer8 := thirteenFourOriginal[ng_cell] qg L 8 0 1 (columnSum f L 8)
    adG (by omega) original.third_mode gLow8 gHigh8
    (original.third_columns 8 (by omega))
  obtain ⟨_gBound,_glBit,grBit,gNextLowEq,gNextRefEq,gBalance⟩ := outer8
  have fEightNine : columnSum f L 8=9 := by omega
  have gLow9 : DecimalDigits.carry qg 9=0 := by omega
  have gHigh9 : DecimalDigits.carry qg (L-9)=1 := by omega
  have continued := supplied_nonfull_B_high_fifth_eighth_nine_tail
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne fEightNine
  obtain ⟨_sameSixth,_sameEarlier,_gapSeven,_width23,
    _nTail,_tailTail,_tailLength,_tailMember,_tailWord,following⟩ := continued
  have ninthLetters : columnSum f L 9=4 ∨ columnSum f L 9=7 ∨
      columnSum f L 9=9 := by
    rcases following with four | seven | nine
    · exact Or.inl four.1
    · exact Or.inr (Or.inl seven.1)
    · exact Or.inr (Or.inr nine)
  have first8 := thirteenFourOriginal[ng_cell] qe (L-2) 8 0 0 6
    adE (by omega) rows.first_mode eLow8 eHigh8
    ((rows.first_columns 8 (by omega)).trans six)
  have second8 := thirteenFourOriginal[ng_cell] qf (L-2) 8 0 1 (qe 8)
    adF (by omega) rows.second_mode fLow8 fHigh8
    (rows.second_columns 8 (by omega))
  have third8 := thirteenFourOriginal[ng_cell] qa (L-2) 8 1 1 (qf 8)
    adA (by omega) rows.third_mode aLow8 aHigh8
    (rows.third_columns 8 (by omega))
  obtain ⟨_eBound8,_elBit8,erBit8,eLowEq8,eHighEq8,eBalance8⟩ := first8
  obtain ⟨_fBound8,_flBit8,frBit8,fLowEq8,fHighEq8,fBalance8⟩ := second8
  obtain ⟨_aBound8,_alBit8,arBit8,aLowEq8,aHighEq8,aBalance8⟩ := third8
  have eThree : qe 8=3 := by omega
  have fEleven : qf 8=11 := by omega
  have aFifteen : qa 8=15 := by omega
  have eLow9 : DecimalDigits.carry qe 9=0 := by omega
  have eHigh9 : DecimalDigits.carry qe (L-2-9)=0 := by omega
  have fLow9 : DecimalDigits.carry qf 9=1 := by omega
  have fHigh9 : DecimalDigits.carry qf (L-2-9)=1 := by omega
  have aLow9 : DecimalDigits.carry qa 9=1 := by omega
  have aHigh9 : DecimalDigits.carry qa (L-2-9)=0 := by omega
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  rw [aFifteen] at aGrow8
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at qReverse8
  have selectedQ := thirteenSixEarlier[thirteen_three_fifteen_source_ports]
    (qq 7) (qq 8) (DecimalDigits.carry qq 8)
    (DecimalDigits.carry qq (J-7)) (DecimalDigits.carry qq (J-8))
    (DecimalDigits.carry qq (J-9))
    qChoices7 (adQ.2.2.1 8 (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-8) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-9) (by omega))
    qReverse8 aGrow8
  obtain ⟨qFive,qNine,qLow8,_qHigh8,qHigh9⟩ := selectedQ
  have qLow9 : DecimalDigits.carry qq 9=0 := by
    change (qq 8+DecimalDigits.carry qq 8)/10=0
    rw [qNine,qLow8]
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  rw [qLow9,qNine,qHigh9] at aGrow9
  change qa 9=qq 9%10 at aGrow9
  have first9 := thirteenFourOriginal[ng_cell] qe (L-2) 9 0 0 (qv 9)
    adE (by omega) rows.first_mode eLow9 eHigh9
    (rows.first_columns 9 (by omega))
  have second9 := thirteenFourOriginal[ng_cell] qf (L-2) 9 1 1 (qe 9)
    adF (by omega) rows.second_mode fLow9 fHigh9
    (rows.second_columns 9 (by omega))
  have third9 := thirteenFourOriginal[ng_cell] qa (L-2) 9 1 0 (qf 9)
    adA (by omega) rows.third_mode aLow9 aHigh9
    (rows.third_columns 9 (by omega))
  have outer9 := thirteenFourOriginal[ng_cell] qg L 9 0 1 (columnSum f L 9)
    adG (by omega) original.third_mode gLow9 gHigh9
    (original.third_columns 9 (by omega))
  have vLow9 : DecimalDigits.carry qv 9=0 := by
    change (qv 8+DecimalDigits.carry qv 8)/10=0
    rw [six,vLow8]
  have uLow9 : DecimalDigits.carry qu 9=1 := by
    change (qu 8+DecimalDigits.carry qu 8)/10=1
    rw [uNine,uLow8]
  have vReverse9 := (folded_carry_transition qv (L-2) 9
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-9=L-2-10 by omega] at vReverse9
  have uReverse9 := (folded_carry_transition qu (L-1) 9
    (by omega) adU.2.2.2.1).2
  rw [uHigh9,show L-1-1-9=L-1-10 by omega] at uReverse9
  have qReverse9 := (folded_carry_transition qq J 9
    (by omega) adQ.2.2.2.1).2
  rw [qHigh9,show J-1-9=J-10 by omega] at qReverse9
  have vGrow9 := thirteenFourGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 9 (by omega) (by omega)
  change qu 9=(qv 9+DecimalDigits.carry qv 9)%10+
    (qv 8+DecimalDigits.carry qv (L-2-9))%10 at vGrow9
  rw [vLow9,six] at vGrow9
  change qu 9=qv 9%10+(6+DecimalDigits.carry qv (L-2-9))%10 at vGrow9
  have uGrow9 := thirteenFourGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 9 (by omega) (by omega)
  change qg 9=(qu 9+DecimalDigits.carry qu 9)%10+
    (qu 8+DecimalDigits.carry qu (L-1-9))%10 at uGrow9
  rw [uLow9,uNine,uHigh9] at uGrow9
  change qg 9=(qu 9+1)%10+9 at uGrow9
  have qChoices9 := thirteen_three_six_ninth_choice
    (qq 9) (qe 9) (qf 9) (qa 9) (qv 9) (qu 9) (qg 9) (columnSum f L 9)
    (DecimalDigits.carry qe 10) (DecimalDigits.carry qe (L-2-10))
    (DecimalDigits.carry qf 10) (DecimalDigits.carry qf (L-2-10))
    (DecimalDigits.carry qa 10) (DecimalDigits.carry qa (L-2-10))
    (DecimalDigits.carry qg 10) (DecimalDigits.carry qg (L-10))
    (DecimalDigits.carry qv (L-2-9)) (DecimalDigits.carry qv (L-2-10))
    (DecimalDigits.carry qu (L-1-10)) (DecimalDigits.carry qq (J-10))
    first9 second9 third9 outer9
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-9) (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-10) (by omega))
    (carry_bounded qu (L-1) adU.2.2.1 (L-1-10) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-10) (by omega))
    vReverse9 uReverse9 qReverse9 aGrow9 vGrow9 uGrow9 ninthLetters
  obtain ⟨_sixthHeld,_earlierHeld,ee,ff,gg,_held,_roomJ,_late,_canG,
    C,_word6,_choicesC,_ports,_word7,_survivors,_cFour,_gOne,_qSeventeen,
    _qLower,_qUpper,_vSeventeen,prefix7⟩ :=
    supplied_nonfull_B_high_fifth_source_sixth_restriction
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne
  have q0 : qq 0=10 := congrArg (fun xs : List Nat => xs.getD 0 0) prefix7
  have q1 : qq 1=12 := congrArg (fun xs : List Nat => xs.getD 1 0) prefix7
  have q2 : qq 2=18 := congrArg (fun xs : List Nat => xs.getD 2 0) prefix7
  have q3 : qq 3=11 := congrArg (fun xs : List Nat => xs.getD 3 0) prefix7
  have q4 : qq 4=17 := congrArg (fun xs : List Nat => xs.getD 4 0) prefix7
  have q5 : qq 5=17 := congrArg (fun xs : List Nat => xs.getD 5 0) prefix7
  have word10 : wordPrefix qq 10=[10,12,18,11,17,17,13,5,9,qq 9] := by
    change [qq 0,qq 1,qq 2,qq 3,qq 4,qq 5,qq 6,qq 7,qq 8,qq 9]=_
    rw [q0,q1,q2,q3,q4,q5,thirteen,qFive,qNine]
  have qLate : 33≤((t-5)-3)-1 := by
    have := original.late
    omega
  have qCanonical : Canonical (orbit 196 (((t-5)-3)-1)) e9 J :=
    rows.fourth.earlier
  exact actual_thirteen_five_nine_tenth_family_impossible
    (((t-5)-3)-1) J (qq 9) e9 qLate qCanonical qChoices9 word10

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible.supplied_nonfull_B_high_fifth_thirteen_three_six_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
