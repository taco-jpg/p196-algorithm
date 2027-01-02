import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction
import P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard
import P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard

/-! SOURCE_ONLY_UNCOMPILED. The SAME supplied return excludes the
source prefix nine/seventeen/three/one/zero followed by a coefficient at most three. -/
namespace P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion

open DecimalDigits FoldedDecimal Direct196Nongrowth
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction
open P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard
open P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

macro "threeOneInterior[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "threeOneFuture[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_source_nine_seventeen_three_one_zero_small_seventh_impossible
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (three : S 4=3)
    (one : S 5=1) (zeroSix : S 6=0) (smallSeven : S 7≤3) : False := by
  have base := supplied_source_nine_seventeen_three_sixth
    K W L S P R Q B rows event nine seventeen three
  obtain ⟨_choices,pFour,rFour,qThree,qFour,bFour,pHigh5,rHigh5,
    pFive,rFive,qFive,bFive,pHigh6,rHigh6,qHigh5⟩ := base
  have stem := threeOneFuture[return_nine_future_ports]
    K W L 0 S P R Q B rows event (by decide) nine
    (by intro _zero; omega) (by intro impossible; omega)
  obtain ⟨_pTwo,_pOuter,_rOuter,_rTwo,qTwoRaw,_one,_zero⟩ := stem
  have qTwo : Q 2=9 := qTwoRaw
  obtain ⟨sAd,pAd,rAd,qAd,bAd,width,nextWidth,sGrow,pFlat,rFlat,
    qGrow,bFlat,sp,pr,rq,qb,_sZero,_sOne,_pZero,_pOne,_rZero,_rOne,
    _qZero,qOne,_pHigh,_rHigh,guards,_nonlow,_restrictions⟩ := rows
  obtain ⟨_two,_room,center,_even,_earlier,_sourceEarlier,_pIn,_pOut,
    _rIn,_rOut,qIn,_pLower,_pUpper,_rLower,_qUpper,_pInner,_rInner,
    _pEquation,_rEquation,_qNotThree,_qNotEight,_pFifteen,_pSeventeen⟩ := event
  have sourceRoom : 7<K := by
    apply Classical.byContradiction
    intro short
    have shortCases : K=6 ∨ K=7 := by omega
    rcases shortCases with six | seven
    · have mirror := sAd.2.2.2.1 2 (by omega)
      rw [six] at mirror
      change S 2=S 3 at mirror
      omega
    · have mirror := sAd.2.2.2.1 2 (by omega)
      rw [seven] at mirror
      change S 2=S 4 at mirror
      omega
  have wCut2 : W-1-2=W-3 := by omega
  have wCut3 : W-1-3=W-4 := by omega
  have qRef4Bit := carry_bounded Q W qAd.2.2.1 (W-4) (by omega)
  have qReverseThree := (folded_carry_transition Q W 3 (by omega) qAd.2.2.2.1).2
  rw [wCut3,qThree] at qReverseThree
  have qHigh3 : carry Q (W-3)=1 := by omega
  have qHigh2 : carry Q (W-2)=1 := by
    simpa only [wCut2,qTwo,qHigh3] using
      (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).2
  have qLow3 : carry Q 3=1 := by
    simpa only [qTwo,qIn] using
      (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).1
  have bTwo : B 2=0 := by
    simpa only [qTwo,qIn,qOne,qHigh2] using
      threeOneInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 2 (by omega) (by omega)
  have bThree : B 3=4 := by
    simpa only [qThree,qLow3,qTwo,qHigh3] using
      threeOneInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 3 (by omega) (by omega)
  have neutral : ∀ j,4≤j → j<4+1 → B j=9 := by
    intro j lower upper
    have same : j=4 := by omega
    simpa only [same] using bFour
  have boundary := nongrowing_zero_four_neutral_run_guard
    L 1 B bAd (by omega) bFlat bTwo bThree (guards 3 (by omega)) neutral
  have bSixLower := nongrowing_fourteen_boundary_next_ge_fourteen
    L 5 B bAd (by omega) bFlat bFive boundary.1 boundary.2.2.1
  have sLow4Bit := carry_bounded S K sAd.2.2.1 4 (by omega)
  have pLow4Bit := carry_bounded P W pAd.2.2.1 4 (by omega)
  have rLow4Bit := carry_bounded R W rAd.2.2.1 4 (by omega)
  have qLow4Bit := carry_bounded Q W qAd.2.2.1 4 (by omega)
  have sLow5 : carry S 5=0 := by
    change (S 4+carry S 4)/10=0
    rw [three]
    omega
  have pLow5 : carry P 5=1 := by
    change (P 4+carry P 4)/10=1
    rw [pFour]
    omega
  have rLow5 : carry R 5=0 := by
    change (R 4+carry R 4)/10=0
    rw [rFour]
    omega
  have qLow5 : carry Q 5=0 := by
    change (Q 4+carry Q 4)/10=0
    rw [qFour]
    omega
  have sLow6 : carry S 6=0 := by
    simpa only [one,sLow5] using
      (folded_carry_transition S K 5 (by omega) sAd.2.2.2.1).1
  have sLow7 : carry S 7=0 := by
    simpa only [zeroSix,sLow6] using
      (folded_carry_transition S K 6 (by omega) sAd.2.2.2.1).1
  have pLow6 : carry P 6=0 := by
    simpa only [pFive,pLow5] using
      (folded_carry_transition P W 5 (by omega) pAd.2.2.2.1).1
  have rLow6 : carry R 6=0 := by
    simpa only [rFive,rLow5] using
      (folded_carry_transition R W 5 (by omega) rAd.2.2.2.1).1
  have qLow6 : carry Q 6=1 := by
    simpa only [qFive,qLow5] using
      (folded_carry_transition Q W 5 (by omega) qAd.2.2.2.1).1
  have kCut6 : K-1-6=K-7 := by omega
  have kCut7 : K-1-7=K-8 := by omega
  have wCut6 : W-1-6=W-7 := by omega
  have wCut7 : W-1-7=W-8 := by omega
  have sBit8 := carry_bounded S K sAd.2.2.1 (K-8) (by omega)
  have pBit8 := carry_bounded P W pAd.2.2.1 (W-8) (by omega)
  have rBit8 := carry_bounded R W rAd.2.2.1 (W-8) (by omega)
  have rBit7 := carry_bounded R W rAd.2.2.1 (W-7) (by omega)
  have qBit7 := carry_bounded Q W qAd.2.2.1 (W-7) (by omega)
  have sReverseSeven := (folded_carry_transition S K 7 sourceRoom sAd.2.2.2.1).2
  rw [kCut7] at sReverseSeven
  have sHigh7 : carry S (K-7)=0 := by omega
  have pSeventh := threeOneInterior[growing_row]
    K W S P sAd width sGrow sp 7 (by omega) sourceRoom
  rw [sLow7,zeroSix,sHigh7] at pSeventh
  have pSeven : P 7=S 7 := by omega
  have pReverseSeven := (folded_carry_transition P W 7 (by omega) pAd.2.2.2.1).2
  rw [wCut7,pSeven] at pReverseSeven
  have pHigh7 : carry P (W-7)=0 := by omega
  have sReverseSix := (folded_carry_transition S K 6 (by omega) sAd.2.2.2.1).2
  rw [kCut6,zeroSix,sHigh7] at sReverseSix
  have sHigh6 : carry S (K-6)=0 := by omega
  have pSixth := threeOneInterior[growing_row]
    K W S P sAd width sGrow sp 6 (by omega) (by omega)
  rw [sLow6,zeroSix,one,sHigh6] at pSixth
  have pSix : P 6=1 := by omega
  have rSixth := folded_emission_no_overflow P W 6
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 6 (by omega),wCut6,pLow6,pSix,pHigh7] at rSixth
  have rSix : R 6=2 := by omega
  have qSixth := folded_emission_no_overflow R W 6
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 6 (by omega),wCut6,rLow6,rSix] at qSixth
  have qSix : Q 6=4+carry R (W-7) := by omega
  have qReverseSix := (folded_carry_transition Q W 6 (by omega) qAd.2.2.2.1).2
  rw [wCut6,qSix] at qReverseSix
  have qHigh6 : carry Q (W-6)=0 := by omega
  have bSixth := threeOneInterior[growing_row]
    W L Q B qAd nextWidth qGrow qb 6 (by omega) (by omega)
  rw [qLow6,qFive,qHigh6,qSix] at bSixth
  have rHigh7 : carry R (W-7)=1 := by omega
  have pLow7 : carry P 7=0 := by
    simpa only [pSix,pLow6] using
      (folded_carry_transition P W 6 (by omega) pAd.2.2.2.1).1
  have rSeventh := folded_emission_no_overflow P W 7
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 7 (by omega),wCut7,pLow7,pSeven] at rSeventh
  have rUpper : R 7≤7 := by omega
  have rReverseSeven := (folded_carry_transition R W 7 (by omega) rAd.2.2.2.1).2
  rw [wCut7,rHigh7] at rReverseSeven
  omega

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion.supplied_source_nine_seventeen_three_one_zero_small_seventh_impossible

end P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion
