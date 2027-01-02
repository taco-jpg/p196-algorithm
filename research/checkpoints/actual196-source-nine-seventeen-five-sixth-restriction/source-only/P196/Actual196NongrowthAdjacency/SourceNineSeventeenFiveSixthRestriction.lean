import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion

/-! SOURCE_ONLY_UNCOMPILED. Same original return, no independently chosen carries. -/
namespace P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.NongrowingZeroFourNineNextGuard
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

macro "seventeenFiveInterior[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "seventeenFiveFuture[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem sixth_join
    (s sh shNext p phNext r rhNext q qh qhNext b : Nat)
    (small : s≤9) (sBit : shNext≤1)
    (pBit : phNext≤1) (rBit : rhNext≤1) (qBit : qhNext≤1)
    (sReverse : sh=(s+shNext)/10)
    (pMap : p=s+5+sh)
    (pReverse : 0=(p+phNext)/10)
    (rMap : r=(p+1)%10+(p+phNext)%10)
    (rReverse : 1=(r+rhNext)/10)
    (qMap : q=r%10+(r+rhNext)%10)
    (qReverse : qh=(q+qhNext)/10)
    (bMap : b=(q+1)%10+(14+qh)%10)
    (gap : b=9 ∨ 14≤b) :
    (s=0 ∨ s=2) ∧ b=9 ∧ phNext=1 ∧
    (s=0 → p=5 ∧ r=12 ∧ q=4 ∧ rhNext=0 ∧ qh=0) ∧
    (s=2 → p=7 ∧ r=16 ∧ q=13 ∧ rhNext=1 ∧ qh=1) := by
  omega

theorem supplied_source_nine_seventeen_five_small_sixth
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17)
    (five : S 4=5) (small : S 5≤9) :
    (S 5=0 ∨ S 5=2) ∧ B 5=9 ∧ carry P (W-6)=1 ∧
    (S 5=0 → P 5=5 ∧ R 5=12 ∧ Q 5=4 ∧
      carry R (W-6)=0 ∧ carry Q (W-5)=0) ∧
    (S 5=2 → P 5=7 ∧ R 5=16 ∧ Q 5=13 ∧
      carry R (W-6)=1 ∧ carry Q (W-5)=1) := by
  have base := seventeenFiveFuture[return_nine_future_ports]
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
  obtain ⟨_sum,_previous,_sNine,_sLow2,sLow3,_sHigh2,_sNextHigh⟩ :=
    pSeventeen pTwo
  have sourceRoom : 5<K := by omega
  have kCut3 : K-1-3=K-4 := by omega
  have kCut4 : K-1-4=K-5 := by omega
  have kCut5 : K-1-5=K-6 := by omega
  have wCut2 : W-1-2=W-3 := by omega
  have wCut3 : W-1-3=W-4 := by omega
  have wCut4 : W-1-4=W-5 := by omega
  have wCut5 : W-1-5=W-6 := by omega
  have sLow4 : carry S 4=1 := by
    simpa only [seventeen,sLow3] using
      (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).1
  have sLow5 : carry S 5=0 := by
    simpa only [five,sLow4] using
      (folded_carry_transition S K 4 (by omega) sAd.2.2.2.1).1
  have sInnerBit := carry_bounded S K sAd.2.2.1 (K-5) (by omega)
  have sReverse4 := (folded_carry_transition S K 4 (by omega) sAd.2.2.2.1).2
  rw [kCut4,five] at sReverse4
  have sHigh4 : carry S (K-4)=0 := by omega
  have sHigh3 : carry S (K-3)=1 := by
    simpa only [kCut3,seventeen,sHigh4] using
      (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).2
  have pThree : P 3=7 := by
    simpa only [seventeen,sLow3,nine,sHigh3] using
      seventeenFiveInterior[growing_row]
        K W S P sAd width sGrow sp 3 (by omega) (by omega)
  have pFour : P 4=13 := by
    simpa only [five,sLow4,seventeen,sHigh4] using
      seventeenFiveInterior[growing_row]
        K W S P sAd width sGrow sp 4 (by omega) (by omega)
  have pLow3 : carry P 3=1 := by
    simpa only [pTwo,pIn] using
      (folded_carry_transition P W 2 (by omega) pAd.2.2.2.1).1
  have pLow4 : carry P 4=0 := by
    simpa only [pThree,pLow3] using
      (folded_carry_transition P W 3 (by omega) pAd.2.2.2.1).1
  have pLow5 : carry P 5=1 := by
    simpa only [pFour,pLow4] using
      (folded_carry_transition P W 4 (by omega) pAd.2.2.2.1).1
  have pInnerBit := carry_bounded P W pAd.2.2.1 (W-5) (by omega)
  have pReverse4 := (folded_carry_transition P W 4 (by omega) pAd.2.2.2.1).2
  rw [wCut4,pFour] at pReverse4
  have pHigh4 : carry P (W-4)=1 := by omega
  have rThree : R 3=16 := by
    simpa only [pr 3 (by omega),wCut3,pThree,pLow3,pHigh4] using
      folded_emission_no_overflow P W 3 (by omega) pAd.2.2.2.1 pFlat
  have rFourth := folded_emission_no_overflow P W 4
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 4 (by omega),wCut4,pFour,pLow4] at rFourth
  have rFour : R 4=6+carry P (W-5) := by omega
  have rLow3 : carry R 3=1 := by
    simpa only [rTwo,rIn] using
      (folded_carry_transition R W 2 (by omega) rAd.2.2.2.1).1
  have rLow4 : carry R 4=1 := by
    simpa only [rThree,rLow3] using
      (folded_carry_transition R W 3 (by omega) rAd.2.2.2.1).1
  have rInnerBit := carry_bounded R W rAd.2.2.1 (W-5) (by omega)
  have rReverse4 := (folded_carry_transition R W 4 (by omega) rAd.2.2.2.1).2
  rw [wCut4,rFour] at rReverse4
  have rHigh4 : carry R (W-4)=0 := by omega
  have qThird := folded_emission_no_overflow R W 3
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 3 (by omega),wCut3,rThree,rLow3,rHigh4] at qThird
  have qThree : Q 3=13 := by omega
  obtain ⟨bFour,qFourthValues⟩ := terminalValues qThree
  have qFourth := folded_emission_no_overflow R W 4
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 4 (by omega),wCut4,rFour,rLow4] at qFourth
  have pHigh5 : carry P (W-5)=0 := by omega
  have rHigh5 : carry R (W-5)=1 := by omega
  have qFour : Q 4=14 := by omega
  have rLow5 : carry R 5=0 := by
    have step := (folded_carry_transition R W 4 (by omega) rAd.2.2.2.1).1
    rw [rFour,rLow4,pHigh5] at step
    exact step
  have qLow3 : carry Q 3=1 := by
    simpa only [qTwo,qIn] using
      (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).1
  have qLow4 : carry Q 4=1 := by
    simpa only [qThree,qLow3] using
      (folded_carry_transition Q W 3 (by omega) qAd.2.2.2.1).1
  have qLow5 : carry Q 5=1 := by
    simpa only [qFour,qLow4] using
      (folded_carry_transition Q W 4 (by omega) qAd.2.2.2.1).1
  have qInnerBit := carry_bounded Q W qAd.2.2.1 (W-4) (by omega)
  have qReverse3 := (folded_carry_transition Q W 3 (by omega) qAd.2.2.2.1).2
  rw [wCut3,qThree] at qReverse3
  have qHigh3 : carry Q (W-3)=1 := by omega
  have qHigh2 : carry Q (W-2)=1 := by
    simpa only [wCut2,qTwo,qHigh3] using
      (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).2
  have bTwo : B 2=0 := by
    simpa only [qTwo,qIn,qOne,qHigh2] using
      seventeenFiveInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 2 (by omega) (by omega)
  have bThree : B 3=4 := by
    simpa only [qThree,qLow3,qTwo,qHigh3] using
      seventeenFiveInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 3 (by omega) (by omega)
  have gap := nongrowing_zero_four_nine_guard_fifth_gap
    L B bAd (by omega) bFlat bTwo bThree bFour (guards 3 (by omega))
  have sNextBit := carry_bounded S K sAd.2.2.1 (K-6) (by omega)
  have sReverse5 := (folded_carry_transition S K 5 sourceRoom sAd.2.2.2.1).2
  rw [kCut5] at sReverse5
  have pFifth := seventeenFiveInterior[growing_row]
    K W S P sAd width sGrow sp 5 (by omega) sourceRoom
  rw [sLow5,five,Nat.add_zero] at pFifth
  have pMap : P 5=S 5+5+carry S (K-5) := by omega
  have pNextBit := carry_bounded P W pAd.2.2.1 (W-6) (by omega)
  have pReverse5 := (folded_carry_transition P W 5 (by omega) pAd.2.2.2.1).2
  rw [wCut5,pHigh5] at pReverse5
  have rFifth := folded_emission_no_overflow P W 5
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 5 (by omega),wCut5,pLow5] at rFifth
  have rNextBit := carry_bounded R W rAd.2.2.1 (W-6) (by omega)
  have rReverse5 := (folded_carry_transition R W 5 (by omega) rAd.2.2.2.1).2
  rw [wCut5,rHigh5] at rReverse5
  have qFifth := folded_emission_no_overflow R W 5
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 5 (by omega),wCut5,rLow5,Nat.add_zero] at qFifth
  have qNextBit := carry_bounded Q W qAd.2.2.1 (W-6) (by omega)
  have qReverse5 := (folded_carry_transition Q W 5 (by omega) qAd.2.2.2.1).2
  rw [wCut5] at qReverse5
  have bFifth := seventeenFiveInterior[growing_row]
    W L Q B qAd nextWidth qGrow qb 5 (by omega) (by omega)
  rw [qLow5,qFour] at bFifth
  exact sixth_join (S 5) (carry S (K-5)) (carry S (K-6))
    (P 5) (carry P (W-6)) (R 5) (carry R (W-6))
    (Q 5) (carry Q (W-5)) (carry Q (W-6)) (B 5)
    small sNextBit pNextBit rNextBit qNextBit sReverse5 pMap pReverse5
    rFifth rReverse5 qFifth qReverse5 bFifth gap

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction.supplied_source_nine_seventeen_five_small_sixth

end P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction
