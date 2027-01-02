import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME supplied source-nine return cannot have source columns3/4 equal16/9.
Only the original rows and index-two event are used. The original event
supplies the room for the true fifth-column reflected carries.
-/
namespace P196.Actual196NongrowthAdjacency.SourceNineSixteenFourthNineExcluded

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

macro "sixteenNineInterior[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "sixteenNineFuture[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_source_nine_sixteen_fourth_nine_impossible
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (sixteen : S 3=16) (fourthNine : S 4=9) : False := by
  have base := sixteenNineFuture[return_nine_future_ports]
    K W L 0 S P R Q B rows event (by decide) nine
    (by intro _zero; omega) (by intro impossible; omega)
  obtain ⟨pTwo,_pOuter,_rOuter,rTwoRaw,qTwoRaw,_one,_zero⟩ := base
  have rTwo : R 2=14 := rTwoRaw
  have qTwo : Q 2=9 := qTwoRaw
  obtain ⟨sAd,pAd,rAd,qAd,_bAd,width,_nextWidth,sGrow,pFlat,rFlat,
    _qGrow,_bFlat,sp,pr,rq,_qb,_sZero,_sOne,_pZero,_pOne,_rZero,_rOne,
    _qZero,_qOne,_pHigh,_rHigh,_guards,_nonlow,restrictions⟩ := rows
  obtain ⟨_two,_room,center,_even,_earlier,_sourceEarlier,pIn,_pOut,
    rIn,_rOut,qIn,_pLower,_pUpper,_rLower,_qUpper,_pInner,_rInner,
    _pEquation,_rEquation,_qNotThree,_qNotEight,_pFifteen,pSeventeen⟩ := event
  obtain ⟨_sum,_previous,_sNine,_sLow2,sLow3,_sHigh2,_sNextHigh⟩ :=
    pSeventeen pTwo
  have kCut3 : K-1-3=K-4 := by omega
  have wCut3 : W-1-3=W-4 := by omega
  have wCut4 : W-1-4=W-5 := by omega
  have sInnerBit := carry_bounded S K sAd.2.2.1 (K-4) (by omega)
  have sReverse3 := (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).2
  rw [kCut3,sixteen] at sReverse3
  have sHigh3 : carry S (K-3)=1 := by omega
  have sLow4 : carry S 4=1 := by
    simpa only [sixteen,sLow3] using
      (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).1
  have pThree : P 3=6 := by
    simpa only [sixteen,sLow3,nine,sHigh3] using
      sixteenNineInterior[growing_row]
        K W S P sAd width sGrow sp 3 (by omega) (by omega)
  have pFourth := sixteenNineInterior[growing_row]
    K W S P sAd width sGrow sp 4 (by omega) (by omega)
  rw [fourthNine,sLow4,sixteen] at pFourth
  have pFourthRange : 6≤P 4 ∧ P 4≤7 := by omega
  have pNextBit := carry_bounded P W pAd.2.2.1 (W-5) (by omega)
  have pReverse4 := (folded_carry_transition P W 4 (by omega) pAd.2.2.2.1).2
  rw [wCut4] at pReverse4
  have pHigh4 : carry P (W-4)=0 := by omega
  have pLow3 : carry P 3=1 := by
    simpa only [pTwo,pIn] using
      (folded_carry_transition P W 2 (by omega) pAd.2.2.2.1).1
  have pLow4 : carry P 4=0 := by
    simpa only [pThree,pLow3] using
      (folded_carry_transition P W 3 (by omega) pAd.2.2.2.1).1
  have rThird := folded_emission_no_overflow P W 3
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 3 (by omega),wCut3,pThree,pLow3,pHigh4] at rThird
  have rThree : R 3=13 := by omega
  have rFourth := folded_emission_no_overflow P W 4
    (by omega) pAd.2.2.2.1 pFlat
  rw [pr 4 (by omega),wCut4,pLow4,Nat.add_zero] at rFourth
  have rFourthRange : 12≤R 4 ∧ R 4≤15 := by omega
  have rNextBit := carry_bounded R W rAd.2.2.1 (W-5) (by omega)
  have rReverse4 := (folded_carry_transition R W 4 (by omega) rAd.2.2.2.1).2
  rw [wCut4] at rReverse4
  have rHigh4 : carry R (W-4)=1 := by omega
  have rLow3 : carry R 3=1 := by
    simpa only [rTwo,rIn] using
      (folded_carry_transition R W 2 (by omega) rAd.2.2.2.1).1
  have qThird := folded_emission_no_overflow R W 3
    (by omega) rAd.2.2.2.1 rFlat
  rw [rq 3 (by omega),wCut3,rThree,rLow3,rHigh4] at qThird
  have qThree : Q 3=8 := by omega
  have qLow3 : carry Q 3=1 := by
    simpa only [qTwo,qIn] using
      (folded_carry_transition Q W 2 (by omega) qAd.2.2.2.1).1
  have qNextBit := carry_bounded Q W qAd.2.2.1 (W-4) (by omega)
  have qReverse3 := (folded_carry_transition Q W 3 (by omega) qAd.2.2.2.1).2
  rw [wCut3,qThree] at qReverse3
  have qHigh3 : carry Q (W-3)=0 := by omega
  have restriction := (restrictions 3 (by omega) (by omega)).2.1
  have impossible : (18 : Nat)%5≠3 := by
    simpa only [qTwo,qThree,qLow3,qHigh3] using restriction
  exact impossible (by decide)

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSixteenFourthNineExcluded.supplied_source_nine_sixteen_fourth_nine_impossible

end P196.Actual196NongrowthAdjacency.SourceNineSixteenFourthNineExcluded
