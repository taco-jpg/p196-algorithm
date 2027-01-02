import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Exclude the exact q6=14, V7=12, V8=15 actual source branch. Derive the
outer eighth-nine letter before using its original grammar continuation.
The original inner growth corner forces V9 small, which conflicts with
that same outer ninth letter. No independent next-letter premise.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible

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

macro "fourteenFifteenEarlier[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveOneImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem fourteen_twelve_fifteen_eighth_ports
    (E F A el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 1 15 el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 0 F al ar) :
    E=17 ∧ F=18 ∧ A=8 ∧ el=1 ∧ er=0 ∧ fl=1 ∧ fr=1 ∧ al=0 ∧ ar=1 := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

private theorem fourteen_eight_ninth_upper
    (Q7 Q8 Q9 low8 low9 high7 high8 high9 A9 : Nat)
    (choices : (Q7=8 ∧ high7=0 ∧ low8=0) ∨
      (Q7=17 ∧ high7=1 ∧ low8=1))
    (qBound : Q8≤18) (h8Bit : high8≤1) (h9Bit : high9≤1)
    (reverse8 : high8=(Q8+high9)/10)
    (growth8 : 8=(Q8+low8)%10+(Q7+high8)%10)
    (growth9 : A9=(Q9+low9)%10+(Q8+high9)%10) :
    A9≤10 := by
  have hCases : high8=0 ∨ high8=1 := by omega
  have sourceCases : Q8=0 ∨ (Q8=9 ∧ high9=1) := by
    rcases choices with eight | seventeen
    · rcases hCases with zero | one
      · rw [eight.1,eight.2.2,zero] at growth8
        change 8=Q8%10+8 at growth8
        exact Or.inl (by omega)
      · rw [eight.1,eight.2.2,one] at growth8
        change 8=Q8%10+9 at growth8
        omega
    · rcases hCases with zero | one
      · rw [seventeen.1,seventeen.2.2,zero] at growth8
        change 8=(Q8+1)%10+7 at growth8
        exact Or.inl (by omega)
      · rw [seventeen.1,seventeen.2.2,one] at growth8
        change 8=(Q8+1)%10+8 at growth8
        exact Or.inr ⟨by omega,by omega⟩
  rcases sourceCases with zero | nine
  · rw [zero] at growth9
    change A9=(Q9+low9)%10+high9%10 at growth9
    omega
  · rw [nine.1,nine.2] at growth9
    change A9=(Q9+low9)%10 at growth9
    omega

private theorem fourteen_fifteen_ninth_small
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 1 0 V el er)
    (second : thirteenFourOriginal[NgCell] F 1 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 0 1 F al ar)
    (upper : A≤10) : V=1 ∨ V=2 := by
  obtain ⟨_eBound,_elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,_flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,_alBit,arBit,aLow,aHigh,aBalance⟩ := third
  have aNine : A=9 := by omega
  have fNine : F=9 := by omega
  have eZero : E=0 := by omega
  omega

theorem supplied_nonfull_B_high_fifth_fourteen_twelve_fifteen_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (fourteen : columnSum e9 J 6=14) (twelve : columnSum v (L-2) 7=12)
    (fifteen : columnSum v (L-2) 8=15) : False := by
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
  have selected7 := fourteenFifteenEarlier[fourteen_twelve_seventh_ports]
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
  let qv := columnSum v (L-2)
  let qu := columnSum u (L-1)
  let qg := columnSum g L
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  obtain ⟨_prior,_tail,uSevenNine,_gSevenFour,_fSevenNine,_uHigh7,
    uHigh8,uLow8,gLow8,gHigh8,vCases,_gapSix,_wider,
    _n,_z,_length,_member,_word,_following⟩ := common
  have vLow8 : DecimalDigits.carry qv 8=1 := by
    rcases vCases with low | high
    · omega
    · exact high.2.2
  have vReverse8 := (folded_carry_transition qv (L-2) 8
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-8=L-2-9 by omega] at vReverse8
  have vNext8Bit := carry_bounded qv (L-2) adV.2.2.1 (L-2-9) (by omega)
  have vHigh8 : DecimalDigits.carry qv (L-2-8)=1 := by
    rw [fifteen] at vReverse8
    omega
  have vGrow8 := thirteenFourGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 8 (by omega) (by omega)
  change qu 8=(qv 8+DecimalDigits.carry qv 8)%10+
    (qv 7+DecimalDigits.carry qv (L-2-8))%10 at vGrow8
  rw [fifteen,vLow8,twelve,vHigh8] at vGrow8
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
  have first8 := thirteenFourOriginal[ng_cell] qe (L-2) 8 1 1 15
    adE (by omega) rows.first_mode eLow8 eHigh8
    ((rows.first_columns 8 (by omega)).trans fifteen)
  have second8 := thirteenFourOriginal[ng_cell] qf (L-2) 8 0 1 (qe 8)
    adF (by omega) rows.second_mode fLow8 fHigh8
    (rows.second_columns 8 (by omega))
  have third8 := thirteenFourOriginal[ng_cell] qa (L-2) 8 1 0 (qf 8)
    adA (by omega) rows.third_mode aLow8 aHigh8
    (rows.third_columns 8 (by omega))
  have selected8 := fourteen_twelve_fifteen_eighth_ports
    (qe 8) (qf 8) (qa 8)
    (DecimalDigits.carry qe 9) (DecimalDigits.carry qe (L-2-9))
    (DecimalDigits.carry qf 9) (DecimalDigits.carry qf (L-2-9))
    (DecimalDigits.carry qa 9) (DecimalDigits.carry qa (L-2-9))
    first8 second8 third8
  obtain ⟨_eSeventeen,_fEighteen,aEight,eLow9,eHigh9,fLow9,fHigh9,
    aLow9,aHigh9⟩ := selected8
  have aGrow8 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 8 (by omega) (by omega)
  change qa 8=(qq 8+DecimalDigits.carry qq 8)%10+
    (qq 7+DecimalDigits.carry qq (J-8))%10 at aGrow8
  rw [aEight] at aGrow8
  have qReverse8 := (folded_carry_transition qq J 8
    (by omega) adQ.2.2.2.1).2
  rw [show J-1-8=J-9 by omega] at qReverse8
  have aGrow9 := thirteenFourGrowing[growing_row]
    J (L-2) qq qa adQ rows.fourth.width_step rows.fourth.mode
    rows.fourth.columns 9 (by omega) (by omega)
  change qa 9=(qq 9+DecimalDigits.carry qq 9)%10+
    (qq 8+DecimalDigits.carry qq (J-9))%10 at aGrow9
  have aUpper := fourteen_eight_ninth_upper
    (qq 7) (qq 8) (qq 9) (DecimalDigits.carry qq 8)
    (DecimalDigits.carry qq 9) (DecimalDigits.carry qq (J-7))
    (DecimalDigits.carry qq (J-8)) (DecimalDigits.carry qq (J-9)) (qa 9)
    qChoices7 (adQ.2.2.1 8 (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-8) (by omega))
    (carry_bounded qq J adQ.2.2.1 (J-9) (by omega))
    qReverse8 aGrow8 aGrow9
  have first9 := thirteenFourOriginal[ng_cell] qe (L-2) 9 1 0 (qv 9)
    adE (by omega) rows.first_mode eLow9 eHigh9
    (rows.first_columns 9 (by omega))
  have second9 := thirteenFourOriginal[ng_cell] qf (L-2) 9 1 1 (qe 9)
    adF (by omega) rows.second_mode fLow9 fHigh9
    (rows.second_columns 9 (by omega))
  have third9 := thirteenFourOriginal[ng_cell] qa (L-2) 9 0 1 (qf 9)
    adA (by omega) rows.third_mode aLow9 aHigh9
    (rows.third_columns 9 (by omega))
  have vChoices := fourteen_fifteen_ninth_small
    (qe 9) (qf 9) (qa 9) (qv 9)
    (DecimalDigits.carry qe 10) (DecimalDigits.carry qe (L-2-10))
    (DecimalDigits.carry qf 10) (DecimalDigits.carry qf (L-2-10))
    (DecimalDigits.carry qa 10) (DecimalDigits.carry qa (L-2-10))
    first9 second9 third9 aUpper
  have vReverse9 := (folded_carry_transition qv (L-2) 9
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-9=L-2-10 by omega] at vReverse9
  have vNext9Bit := carry_bounded qv (L-2) adV.2.2.1 (L-2-10) (by omega)
  have vHigh9 : DecimalDigits.carry qv (L-2-9)=0 := by
    rcases vChoices with one | two <;> omega
  have vLow9 : DecimalDigits.carry qv 9=1 := by
    change (qv 8+DecimalDigits.carry qv 8)/10=1
    rw [fifteen,vLow8]
  have uLow9 : DecimalDigits.carry qu 9=1 := by
    change (qu 8+DecimalDigits.carry qu 8)/10=1
    rw [uNine,uLow8]
  have vGrow9 := thirteenFourGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 9 (by omega) (by omega)
  change qu 9=(qv 9+DecimalDigits.carry qv 9)%10+
    (qv 8+DecimalDigits.carry qv (L-2-9))%10 at vGrow9
  rw [vLow9,fifteen,vHigh9] at vGrow9
  change qu 9=(qv 9+1)%10+5 at vGrow9
  have uChoices : qu 9=7 ∨ qu 9=8 := by
    rcases vChoices with one | two
    · rw [one] at vGrow9
      exact Or.inl (by omega)
    · rw [two] at vGrow9
      exact Or.inr (by omega)
  have uGrow9 := thirteenFourGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 9 (by omega) (by omega)
  change qg 9=(qu 9+DecimalDigits.carry qu 9)%10+
    (qu 8+DecimalDigits.carry qu (L-1-9))%10 at uGrow9
  rw [uLow9,uNine,uHigh9] at uGrow9
  change qg 9=(qu 9+1)%10+9 at uGrow9
  have gChoices : qg 9=17 ∨ qg 9=18 := by
    rcases uChoices with seven | eight
    · rw [seven] at uGrow9
      exact Or.inl (by omega)
    · rw [eight] at uGrow9
      exact Or.inr (by omega)
  have outer9 := thirteenFourOriginal[ng_cell] qg L 9 0 1 (columnSum f L 9)
    adG (by omega) original.third_mode gLow9 gHigh9
    (original.third_columns 9 (by omega))
  obtain ⟨_gBound9,_glBit9,grBit9,gLowEq9,gHighEq9,gBalance9⟩ := outer9
  rcases gChoices with seventeen | eighteen <;>
    rcases ninthLetters with four | seven | nine <;> omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible.supplied_nonfull_B_high_fifth_fourteen_twelve_fifteen_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveFifteenImpossible
