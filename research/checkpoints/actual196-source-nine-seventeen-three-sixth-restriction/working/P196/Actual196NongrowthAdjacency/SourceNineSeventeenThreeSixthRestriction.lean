import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion

/-! SOURCE_ONLY_UNCOMPILED. The SAME supplied source-nine/seventeen/three
return forces its sixth source coefficient to one or ten. -/
namespace P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction

open DecimalDigits FoldedDecimal
open Direct196Nongrowth
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

macro "seventeenThreeInterior[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "seventeenThreeFuture[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem sixth_join
    (s sh shNext p phNext r rhNext q qh qhNext b : Nat)
    (sBound : s≤18) (sBit : shNext≤1) (pBit : phNext≤1)
    (rBit : rhNext≤1) (qBit : qhNext≤1)
    (sReverse : sh=(s+shNext)/10)
    (pMap : p=s%10+3+sh)
    (pReverse : 0=(p+phNext)/10)
    (rMap : r=(p+1)%10+(p+phNext)%10)
    (rReverse : 0=(r+rhNext)/10)
    (qMap : q=r+(r+rhNext)%10)
    (qReverse : qh=(q+qhNext)/10)
    (bMap : b=q%10+(5+qh)%10)
    (gap : b=9 ∨ 14≤b) :
    ((p=4 ∧ (s=1 ∨ s=10)) ∨ (p=9 ∧ (s=6 ∨ s=15))) ∧
      r=9 ∧ q=18 ∧ b=14 ∧ phNext=0 ∧ rhNext=0 ∧ qh=1 := by
  have shBit : sh≤1 := by omega
  have pBound : p≤9 := by omega
  have rBound : r≤9 := by omega
  have pLower : 3≤p := by omega
  have exactValues : r=9 ∧ q=18 ∧ b=14 ∧ phNext=0 ∧
      rhNext=0 ∧ qh=1 := by omega
  refine ⟨?_,exactValues⟩
  omega

private theorem large_seventh_impossible
    (p phNext r rhNext q qh qhNext b : Nat)
    (pLower : 5≤p) (pBit : phNext≤1)
    (rBit : rhNext≤1) (qBit : qhNext≤1)
    (pReverse : 0=(p+phNext)/10)
    (rMap : r=(p+1)%10+(p+phNext)%10)
    (rReverse : 0=(r+rhNext)/10)
    (qMap : q=r+(r+rhNext)%10)
    (qReverse : qh=(q+qhNext)/10)
    (bMap : b=(q+1)%10+(18+qh)%10)
    (notEighteen : b≠18) : False := by
  have pBound : p≤9 := by omega
  have rBound : r≤9 := by omega
  have pNine : p=9 := by omega
  have pHighZero : phNext=0 := by omega
  have rNine : r=9 := by omega
  have rHighZero : rhNext=0 := by omega
  have qEighteen : q=18 := by omega
  have qHighOne : qh=1 := by omega
  have bEighteen : b=18 := by omega
  exact notEighteen bEighteen

theorem supplied_source_nine_seventeen_three_sixth
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (three : S 4=3) :
    (S 5=1 ∨ S 5=10) ∧
      P 4=11 ∧ R 4=2 ∧ Q 3=13 ∧ Q 4=5 ∧ B 4=9 ∧
      carry P (W-5)=0 ∧ carry R (W-5)=0 ∧
      P 5=4 ∧ R 5=9 ∧ Q 5=18 ∧ B 5=14 ∧
      carry P (W-6)=0 ∧ carry R (W-6)=0 ∧ carry Q (W-5)=1 := by
  have base := seventeenThreeFuture[return_nine_future_ports]
    K W L 0 S P R Q B rows event (by decide) nine
    (by intro _zero; omega) (by intro impossible; omega)
  obtain ⟨pTwo,_pOuter,_rOuter,rTwoRaw,qTwoRaw,_one,_zero⟩ := base
  have rTwo : R 2=14 := rTwoRaw
  have qTwo : Q 2=9 := qTwoRaw
  have terminalValues : Q 3=13 → B 4=9 ∧ (Q 4=5 ∨ Q 4=14) := by
    intro thirteen
    exact supplied_return_terminal_thirteen_fourth_values
      K W L S P R Q B rows event qTwo thirteen
  obtain ⟨sAd,pAd,rAd,qAd,bAd,width,nextWidth,sGrow,pFlat,rFlat,
    qGrow,bFlat,sp,pr,rq,qb,_sZero,_sOne,_pZero,_pOne,_rZero,_rOne,
    _qZero,qOne,_pHigh,_rHigh,guards,_nonlow,_restrictions⟩ := rows
  obtain ⟨_two,_room,center,_even,_earlier,_sourceEarlier,pIn,_pOut,
    rIn,_rOut,qIn,_pLower,_pUpper,_rLower,_qUpper,_pInner,_rInner,
    _pEquation,_rEquation,_qNotThree,_qNotEight,_pFifteen,pSeventeen⟩ := event
  obtain ⟨_sum,_previous,_sNine,_sLow2,sLow3,_sHigh2,_sNextHigh⟩ := pSeventeen pTwo
  have kCut3 : K-1-3=K-4 := by omega
  have kCut4 : K-1-4=K-5 := by omega
  have wCut3 : W-1-3=W-4 := by omega
  have wCut4 : W-1-4=W-5 := by omega
  have sReverse3 := (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).2
  have sInnerBit := carry_bounded S K sAd.2.2.1 (K-4) (by omega)
  rw [kCut3,seventeen] at sReverse3
  have sHigh3 : carry S (K-3)=1 := by omega
  have sLow4 : carry S 4=1 := by
    simpa only [seventeen,sLow3] using
      (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).1
  have pThree : P 3=7 := by
    simpa only [seventeen,sLow3,nine,sHigh3] using
      seventeenThreeInterior[growing_row]
        K W S P sAd width sGrow sp 3 (by omega) (by omega)
  have pLow3 : carry P 3=1 := by
    simpa only [pTwo,pIn] using
      (folded_carry_transition P W 2 (by omega) pAd.2.2.2.1).1
  have pLow4 : carry P 4=0 := by
    simpa only [pThree,pLow3] using
      (folded_carry_transition P W 3 (by omega) pAd.2.2.2.1).1
  have rLow3 : carry R 3=1 := by
    simpa only [rTwo,rIn] using
      (folded_carry_transition R W 2 (by omega) rAd.2.2.2.1).1
  have pInnerBit := carry_bounded P W pAd.2.2.1 (W-4) (by omega)
  have rInnerBit := carry_bounded R W rAd.2.2.1 (W-4) (by omega)
  have rThird := folded_emission_no_overflow P W 3
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 3 (by omega),wCut3,pThree,pLow3] at rThird
  have rThree : R 3=15+carry P (W-4) := by omega
  have rOrdinary := (folded_carry_transition R W 3 (by omega) rAd.2.2.2.1).1
  rw [rThree,rLow3] at rOrdinary
  have rLow4 : carry R 4=1 := by omega
  have qThird := folded_emission_no_overflow R W 3
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 3 (by omega),wCut3,rThree,rLow3] at qThird
  have qThree : Q 3=11+2*carry P (W-4)+carry R (W-4) := by omega
  have qLow3 : carry Q 3=1 := by
    simpa only [qTwo,qIn] using
      (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).1
  have qOrdinary := (folded_carry_transition Q W 3 (by omega) qAd.2.2.2.1).1
  rw [qThree,qLow3] at qOrdinary
  have qLow4 : carry Q 4=1 := by omega

  have sReverse := (folded_carry_transition S K 4 (by omega) sAd.2.2.2.1).2
  rw [kCut4] at sReverse
  have pFourth := seventeenThreeInterior[growing_row]
    K W S P sAd width sGrow sp 4 (by omega) (by omega)
  rw [sLow4,seventeen] at pFourth
  have pReverse := (folded_carry_transition P W 4 (by omega) pAd.2.2.2.1).2
  rw [wCut4] at pReverse
  have rFourth := folded_emission_no_overflow P W 4
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 4 (by omega),wCut4,pLow4,Nat.add_zero] at rFourth
  have rReverse := (folded_carry_transition R W 4 (by omega) rAd.2.2.2.1).2
  rw [wCut4] at rReverse
  have qFourth := folded_emission_no_overflow R W 4
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 4 (by omega),wCut4,rLow4] at qFourth
  have qReverse := (folded_carry_transition Q W 4 (by omega) qAd.2.2.2.1).2
  rw [wCut4] at qReverse
  have bFourth := seventeenThreeInterior[growing_row]
    W L Q B qAd nextWidth qGrow qb 4 (by omega) (by omega)
  rw [qLow4] at bFourth
  have sNextBit4 := carry_bounded S K sAd.2.2.1 (K-5) (by omega)
  have pNextBit4 := carry_bounded P W pAd.2.2.1 (W-5) (by omega)
  have rNextBit4 := carry_bounded R W rAd.2.2.1 (W-5) (by omega)
  have qNextBit4 := carry_bounded Q W qAd.2.2.1 (W-5) (by omega)
  have sHigh4 : carry S (K-4)=0 := by
    rw [three] at sReverse
    omega
  have pFour : P 4=11 := by
    rw [three,sHigh4] at pFourth
    omega
  have pHigh4 : carry P (W-4)=1 := by
    rw [pFour] at pReverse
    omega
  have rFourRaw : R 4=2+carry P (W-5) := by
    rw [pFour] at rFourth
    omega
  have rHigh4 : carry R (W-4)=0 := by
    rw [rFourRaw] at rReverse
    omega
  have qThirteen : Q 3=13 := by omega
  have terminal := terminalValues qThirteen
  have bFour : B 4=9 := terminal.1
  have fourthCuts : Q 4=5 ∧ carry P (W-5)=0 ∧ carry R (W-5)=0 := by
    rw [rFourRaw] at qFourth
    rcases terminal.2 with five | fourteen <;> omega
  obtain ⟨qFour,pHigh5,rHigh5⟩ := fourthCuts
  have rFour : R 4=2 := by omega
  have sLow5 : carry S 5=0 := by
    simpa only [three,sLow4] using
      (folded_carry_transition S K 4 (by omega) sAd.2.2.2.1).1
  have pLow5 : carry P 5=1 := by
    simpa only [pFour,pLow4] using
      (folded_carry_transition P W 4 (by omega) pAd.2.2.2.1).1
  have rLow5 : carry R 5=0 := by
    simpa only [rFour,rLow4] using
      (folded_carry_transition R W 4 (by omega) rAd.2.2.2.1).1
  have qLow5 : carry Q 5=0 := by
    simpa only [qFour,qLow4] using
      (folded_carry_transition Q W 4 (by omega) qAd.2.2.2.1).1
  have qHighBit4 := carry_bounded Q W qAd.2.2.1 (W-4) (by omega)
  have qReverse3 := (folded_carry_transition Q W 3 (by omega) qAd.2.2.2.1).2
  rw [wCut3,qThirteen] at qReverse3
  have qHigh3 : carry Q (W-3)=1 := by omega
  have wCut2 : W-1-2=W-3 := by omega
  have qHigh2 : carry Q (W-2)=1 := by
    simpa only [wCut2,qTwo,qHigh3] using
      (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).2
  have bTwo : B 2=0 := by
    simpa only [qTwo,qIn,qOne,qHigh2] using
      seventeenThreeInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 2 (by omega) (by omega)
  have bThree : B 3=4 := by
    simpa only [qThirteen,qLow3,qTwo,qHigh3] using
      seventeenThreeInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 3 (by omega) (by omega)
  have fifthGap := nongrowing_zero_four_nine_guard_fifth_gap
    L B bAd (by omega) bFlat bTwo bThree bFour (guards 3 (by omega))
  have kCut5 : K-1-5=K-6 := by omega
  have wCut5 : W-1-5=W-6 := by omega
  have sourceBound5 := sAd.2.2.1 5 (by omega)
  have sNextBit5 := carry_bounded S K sAd.2.2.1 (K-6) (by omega)
  have pNextBit5 := carry_bounded P W pAd.2.2.1 (W-6) (by omega)
  have rNextBit5 := carry_bounded R W rAd.2.2.1 (W-6) (by omega)
  have qNextBit5 := carry_bounded Q W qAd.2.2.1 (W-6) (by omega)
  have sReverse5 := (folded_carry_transition S K 5 (by omega) sAd.2.2.2.1).2
  rw [kCut5] at sReverse5
  have pFifth := seventeenThreeInterior[growing_row]
    K W S P sAd width sGrow sp 5 (by omega) (by omega)
  rw [sLow5,three,Nat.add_zero] at pFifth
  have pMap5 : P 5=S 5%10+3+carry S (K-5) := by omega
  have pReverse5 := (folded_carry_transition P W 5 (by omega) pAd.2.2.2.1).2
  rw [wCut5,pHigh5] at pReverse5
  have rFifth := folded_emission_no_overflow P W 5
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 5 (by omega),wCut5,pLow5] at rFifth
  have rReverse5 := (folded_carry_transition R W 5 (by omega) rAd.2.2.2.1).2
  rw [wCut5,rHigh5] at rReverse5
  have rBound5 : R 5≤9 := by omega
  have qFifth := folded_emission_no_overflow R W 5
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 5 (by omega),wCut5,rLow5,Nat.add_zero] at qFifth
  have qMap5 : Q 5=R 5+(R 5+carry R (W-6))%10 := by omega
  have qReverse5 := (folded_carry_transition Q W 5 (by omega) qAd.2.2.2.1).2
  rw [wCut5] at qReverse5
  have bFifth := seventeenThreeInterior[growing_row]
    W L Q B qAd nextWidth qGrow qb 5 (by omega) (by omega)
  rw [qLow5,qFour,Nat.add_zero] at bFifth
  have joined := sixth_join
    (S 5) (carry S (K-5)) (carry S (K-6))
    (P 5) (carry P (W-6)) (R 5) (carry R (W-6))
    (Q 5) (carry Q (W-5)) (carry Q (W-6)) (B 5)
    sourceBound5 sNextBit5 pNextBit5 rNextBit5 qNextBit5
    sReverse5 pMap5 pReverse5 rFifth rReverse5 qMap5 qReverse5 bFifth fifthGap
  obtain ⟨choices,rFive,qFive,bFive,pHigh6,rHigh6,qHigh5⟩ := joined
  have sourceRoomSeven : 6<K := by
    apply Classical.byContradiction
    intro short
    have six : K=6 := by omega
    have mirror := sAd.2.2.2.1 2 (by omega)
    rw [six] at mirror
    change S 2=S 3 at mirror
    omega
  have chosen : P 5=4 ∧ (S 5=1 ∨ S 5=10) := by
    rcases choices with small | large
    · exact small
    · obtain ⟨pFiveNine,sLarge⟩ := large
      exfalso
      have pLow6 : carry P 6=1 := by
        simpa only [pFiveNine,pLow5] using
          (folded_carry_transition P W 5 (by omega) pAd.2.2.2.1).1
      have rLow6 : carry R 6=0 := by
        simpa only [rFive,rLow5] using
          (folded_carry_transition R W 5 (by omega) rAd.2.2.2.1).1
      have qLow6 : carry Q 6=1 := by
        simpa only [qFive,qLow5] using
          (folded_carry_transition Q W 5 (by omega) qAd.2.2.2.1).1
      have pSixth := seventeenThreeInterior[growing_row]
        K W S P sAd width sGrow sp 6 (by omega) sourceRoomSeven
      have pSixLower : 5≤P 6 := by
        rcases sLarge with six | fifteen
        · rw [six] at pSixth
          omega
        · rw [fifteen] at pSixth
          omega
      have wCut6 : W-1-6=W-7 := by omega
      have pNextBit6 := carry_bounded P W pAd.2.2.1 (W-7) (by omega)
      have rNextBit6 := carry_bounded R W rAd.2.2.1 (W-7) (by omega)
      have qNextBit6 := carry_bounded Q W qAd.2.2.1 (W-7) (by omega)
      have pReverse6 := (folded_carry_transition P W 6 (by omega) pAd.2.2.2.1).2
      rw [wCut6,pHigh6] at pReverse6
      have rSixth := folded_emission_no_overflow P W 6
        (by omega) pAd.2.2.2.1 pFlat
      rw [pr 6 (by omega),wCut6,pLow6] at rSixth
      have rReverse6 := (folded_carry_transition R W 6 (by omega) rAd.2.2.2.1).2
      rw [wCut6,rHigh6] at rReverse6
      have rBound6 : R 6≤9 := by omega
      have qSixth := folded_emission_no_overflow R W 6
        (by omega) rAd.2.2.2.1 rFlat
      rw [rq 6 (by omega),wCut6,rLow6,Nat.add_zero] at qSixth
      have qMap6 : Q 6=R 6+(R 6+carry R (W-7))%10 := by omega
      have qReverse6 := (folded_carry_transition Q W 6 (by omega) qAd.2.2.2.1).2
      rw [wCut6] at qReverse6
      have bSixth := seventeenThreeInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 6 (by omega) (by omega)
      rw [qLow6,qFive] at bSixth
      have notEighteen : B 6≠18 := by
        intro eighteen
        have guard := guards 6 (by omega)
        rw [eighteen] at guard
        unfold DoubleLowGuard at guard
        omega
      exact large_seventh_impossible
        (P 6) (carry P (W-7)) (R 6) (carry R (W-7))
        (Q 6) (carry Q (W-6)) (carry Q (W-7)) (B 6)
        pSixLower pNextBit6 rNextBit6 qNextBit6 pReverse6 rSixth
        rReverse6 qMap6 qReverse6 bSixth notEighteen
  exact ⟨chosen.2,pFour,rFour,qThirteen,qFour,bFour,pHigh5,rHigh5,
    chosen.1,rFive,qFive,bFive,pHigh6,rHigh6,qHigh5⟩

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction.supplied_source_nine_seventeen_three_sixth

end P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeSixthRestriction
