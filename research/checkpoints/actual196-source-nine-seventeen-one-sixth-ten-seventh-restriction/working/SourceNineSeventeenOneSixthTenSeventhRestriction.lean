import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthRestriction

/-! SOURCE_ONLY_UNCOMPILED. The SAME supplied outgoing return at source
sixth index ten reuses the original exact scalar join one column later. -/
namespace P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

macro "tenSeventhInterior[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "tenSeventhScalar[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthRestriction
  let owner := `P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_source_nine_seventeen_one_sixth_ten_seventh
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (one : S 4=1)
    (sixthTen : S 6=10) :
    (ReturnRows K W L S P R Q B ∧
    ReturnInteriorAt K W S P R Q 2 ∧
    S 2=9 ∧ S 3=17 ∧ S 4=1 ∧
    P 2=17 ∧ R 2=14 ∧ Q 2=9 ∧
    carry S (K-4)=0 ∧ carry S 4=1 ∧ carry S 5=0 ∧
    P 3=7 ∧ P 4=9 ∧ carry P (W-4)=1 ∧ carry P (W-5)=1 ∧
    R 3=16 ∧ R 4=9 ∧ carry R (W-4)=1 ∧ carry R (W-5)=1 ∧
    Q 3=14 ∧ Q 4=0 ∧
    (S 5=8 ∨ S 5=17) ∧ P 5=9 ∧ R 5=9 ∧ Q 5=0 ∧
    carry P (W-6)=1 ∧ carry R (W-6)=1 ∧
    (S 5=8 → carry S (K-5)=0) ∧
    (S 5=17 → carry S (K-5)=1)) ∧
    P 6=9 ∧ R 6=9 ∧ Q 6=0 ∧
    carry P (W-7)=1 ∧ carry R (W-7)=1 ∧
    ((S 7=8 ∨ S 7=17) ∧ P 7=9 ∧ R 7=9 ∧ Q 7=0 ∧
      carry P (W-8)=1 ∧ carry R (W-8)=1 ∧
      (S 7=8 → carry S (K-7)=0) ∧
      (S 7=17 → carry S (K-7)=1)) := by
  have kept := supplied_source_nine_seventeen_one_sixth
    K W L S P R Q B rows event nine seventeen one
  have base := kept
  obtain ⟨_keptRows,_keptEvent,_sTwo,_sThree,_sFour,pTwo,rTwo,qTwo,
    _sHigh4,_sLow4,sLow5,pThree,pFour,_pHigh4,_pHigh5,
    rThree,rFour,_rHigh4,_rHigh5,qThree,qFour,
    choices,pFive,rFive,qFive,pHigh6,rHigh6,_sEightHigh,_sSeventeenHigh⟩ := base
  obtain ⟨sAd,pAd,rAd,_qAd,_bAd,width,_nextWidth,sGrow,pFlat,rFlat,
    _qGrow,_bFlat,sp,pr,rq,_qb,_sZero,_sOne,_pZero,_pOne,_rZero,_rOne,
    _qZero,_qOne,_pHigh,_rHigh,_guards,_nonlow,_restrictions⟩ := rows
  obtain ⟨_two,_room,center,_even,_earlier,_sourceEarlier,_pIn,_pOut,
    _rIn,_rOut,_qIn,_pLower,_pUpper,_rLower,_qUpper,_pInner,_rInner,
    _pEquation,_rEquation,_qNotThree,_qNotEight,_pFifteen,_pSeventeen⟩ := event
  have sourceRoom : 7<K := by
    apply Classical.byContradiction
    intro short
    have widthCases : K=6 ∨ K=7 := by omega
    rcases widthCases with six | seven
    · have mirror := sAd.2.2.2.1 2 (by omega)
      rw [six] at mirror
      change S 2=S 3 at mirror
      omega
    · have mirror := sAd.2.2.2.1 2 (by omega)
      rw [seven] at mirror
      change S 2=S 4 at mirror
      omega
  have kCut6 : K-1-6=K-7 := by omega
  have kCut7 : K-1-7=K-8 := by omega
  have wCut6 : W-1-6=W-7 := by omega
  have wCut7 : W-1-7=W-8 := by omega
  have sBit7 := carry_bounded S K sAd.2.2.1 (K-7) (by omega)
  have sReverse6 := (folded_carry_transition S K 6 (by omega) sAd.2.2.2.1).2
  rw [kCut6,sixthTen] at sReverse6
  have sHigh6 : carry S (K-6)=1 := by omega
  have sOrdinary6 := (folded_carry_transition S K 5 (by omega) sAd.2.2.2.1).1
  rw [sLow5] at sOrdinary6
  have pSixth := tenSeventhInterior[growing_row]
    K W S P sAd width sGrow sp 6 (by omega) (by omega)
  rw [sixthTen,sHigh6] at pSixth
  have pSix : P 6=9 := by
    rcases choices with eight | seventeenAtFive
    · omega
    · omega
  have pLow3Bit := carry_bounded P W pAd.2.2.1 3 (by omega)
  have rLow3Bit := carry_bounded R W rAd.2.2.1 3 (by omega)
  have pLow4 : carry P 4=0 := by
    change (P 3+carry P 3)/10=0
    rw [pThree]
    omega
  have rLow4 : carry R 4=1 := by
    change (R 3+carry R 3)/10=1
    rw [rThree]
    omega
  have pLow5 : carry P 5=0 := by
    simpa only [pFour,pLow4] using
      (folded_carry_transition P W 4 (by omega) pAd.2.2.2.1).1
  have rLow5 : carry R 5=1 := by
    simpa only [rFour,rLow4] using
      (folded_carry_transition R W 4 (by omega) rAd.2.2.2.1).1
  have pLow6 : carry P 6=0 := by
    simpa only [pFive,pLow5] using
      (folded_carry_transition P W 5 (by omega) pAd.2.2.2.1).1
  have rLow6 : carry R 6=1 := by
    simpa only [rFive,rLow5] using
      (folded_carry_transition R W 5 (by omega) rAd.2.2.2.1).1
  have pBit7 := carry_bounded P W pAd.2.2.1 (W-7) (by omega)
  have rBit7 := carry_bounded R W rAd.2.2.1 (W-7) (by omega)
  have pReverse6 := (folded_carry_transition P W 6 (by omega) pAd.2.2.2.1).2
  rw [wCut6,pSix,pHigh6] at pReverse6
  have pHigh7 : carry P (W-7)=1 := by omega
  have rSixth := folded_emission_no_overflow P W 6
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 6 (by omega),wCut6,pLow6,pSix,pHigh7] at rSixth
  have rSix : R 6=9 := rSixth
  have rReverse6 := (folded_carry_transition R W 6 (by omega) rAd.2.2.2.1).2
  rw [wCut6,rSix,rHigh6] at rReverse6
  have rHigh7 : carry R (W-7)=1 := by omega
  have qSixth := folded_emission_no_overflow R W 6
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 6 (by omega),wCut6,rLow6,rSix,rHigh7] at qSixth
  have qSix : Q 6=0 := qSixth
  have sLow6Bit := carry_bounded S K sAd.2.2.1 6 (by omega)
  have sLow7 : carry S 7=1 := by
    change (S 6+carry S 6)/10=1
    rw [sixthTen]
    omega
  have pLow7 : carry P 7=0 := by
    simpa only [pSix,pLow6] using
      (folded_carry_transition P W 6 (by omega) pAd.2.2.2.1).1
  have rLow7 : carry R 7=1 := by
    simpa only [rSix,rLow6] using
      (folded_carry_transition R W 6 (by omega) rAd.2.2.2.1).1
  have sNextBit := carry_bounded S K sAd.2.2.1 (K-8) (by omega)
  have pNextBit := carry_bounded P W pAd.2.2.1 (W-8) (by omega)
  have rNextBit := carry_bounded R W rAd.2.2.1 (W-8) (by omega)
  have sReverse7 := (folded_carry_transition S K 7 sourceRoom sAd.2.2.2.1).2
  rw [kCut7] at sReverse7
  have pSeventh := tenSeventhInterior[growing_row]
    K W S P sAd width sGrow sp 7 (by omega) sourceRoom
  rw [sLow7,sixthTen] at pSeventh
  have smallDelay : (10+carry S (K-7))%10=carry S (K-7) := by omega
  rw [smallDelay] at pSeventh
  have pReverse7 := (folded_carry_transition P W 7 (by omega) pAd.2.2.2.1).2
  rw [wCut7,pHigh7] at pReverse7
  have sSeventhBound := sAd.2.2.1 7 sourceRoom
  have pMap : P 7=S 7%10+1+carry S (K-7) := by omega
  have rSeventh := folded_emission_no_overflow P W 7
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 7 (by omega),wCut7,pLow7,Nat.add_zero] at rSeventh
  have rReverse7 := (folded_carry_transition R W 7 (by omega) rAd.2.2.2.1).2
  rw [wCut7,rHigh7] at rReverse7
  have qSeventh := folded_emission_no_overflow R W 7
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 7 (by omega),wCut7,rLow7] at qSeventh
  have sBound := sAd.2.2.1 7 sourceRoom
  have seventh := tenSeventhScalar[sixth_one_join]
    (S 7) (carry S (K-7)) (carry S (K-8))
    (P 7) (carry P (W-8)) (R 7) (carry R (W-8)) (Q 7)
    sBound sNextBit pNextBit rNextBit sReverse7 pMap pReverse7
    rSeventh rReverse7 qSeventh
  exact ⟨kept,pSix,rSix,qSix,pHigh7,rHigh7,seventh⟩

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction.supplied_source_nine_seventeen_one_sixth_ten_seventh

end P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction
