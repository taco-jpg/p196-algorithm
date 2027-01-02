import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveZeroSeventhRestriction

/-! SOURCE_ONLY_UNCOMPILED. Original local boundary facts are recovered on the SAME supplied return; the next column then contradicts the genuine growing emission. -/
namespace P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveZeroExclusion

open DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.NongrowingZeroFourNeutralRunGuard
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveSixthRestriction
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenSixSmallSixthExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

macro "seventeenFiveZeroExitInterior[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.ThreeEntryElevenReturnInterior
  let owner := `Direct196Nongrowth.ThreeEntryElevenReturnInterior
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "seventeenFiveZeroExitFuture[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenCoupledFuturePorts
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_source_nine_seventeen_five_zero_boundary
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17)
    (five : S 4=5) (zero : S 5=0) :
    6<K ∧ carry B 6=0 ∧ carry B (L-6)=1 ∧
      carry (nextColumns B L) (L-6)=1 ∧ carry Q 6=0 := by
  have sixth := supplied_source_nine_seventeen_five_small_sixth
    K W L S P R Q B rows event nine seventeen five (by omega)
  obtain ⟨_choices,bFive,_pHigh6,zeroCase,_twoCase⟩ := sixth
  obtain ⟨_pFive,_rFive,qFive,_rHigh6,_qHigh5⟩ := zeroCase zero
  have base := seventeenFiveZeroExitFuture[return_nine_future_ports]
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
  have wCut2 : W-1-2=W-3 := by omega
  have wCut3 : W-1-3=W-4 := by omega
  have wCut4 : W-1-4=W-5 := by omega
  have sLow4 : carry S 4=1 := by
    simpa only [seventeen,sLow3] using
      (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).1
  have sInnerBit := carry_bounded S K sAd.2.2.1 (K-5) (by omega)
  have sReverse4 := (folded_carry_transition S K 4 (by omega) sAd.2.2.2.1).2
  rw [kCut4,five] at sReverse4
  have sHigh4 : carry S (K-4)=0 := by omega
  have sHigh3 : carry S (K-3)=1 := by
    simpa only [kCut3,seventeen,sHigh4] using
      (folded_carry_transition S K 3 (by omega) sAd.2.2.2.1).2
  have pThree : P 3=7 := by
    simpa only [seventeen,sLow3,nine,sHigh3] using
      seventeenFiveZeroExitInterior[growing_row]
        K W S P sAd width sGrow sp 3 (by omega) (by omega)
  have pFour : P 4=13 := by
    simpa only [five,sLow4,seventeen,sHigh4] using
      seventeenFiveZeroExitInterior[growing_row]
        K W S P sAd width sGrow sp 4 (by omega) (by omega)
  have pLow3 : carry P 3=1 := by
    simpa only [pTwo,pIn] using
      (folded_carry_transition P W 2 (by omega) pAd.2.2.2.1).1
  have pLow4 : carry P 4=0 := by
    simpa only [pThree,pLow3] using
      (folded_carry_transition P W 3 (by omega) pAd.2.2.2.1).1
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
      seventeenFiveZeroExitInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 2 (by omega) (by omega)
  have bThree : B 3=4 := by
    simpa only [qThree,qLow3,qTwo,qHigh3] using
      seventeenFiveZeroExitInterior[growing_row]
        W L Q B qAd nextWidth qGrow qb 3 (by omega) (by omega)
  have sourceRoomSeven : 6<K := by
    apply Classical.byContradiction
    intro short
    have six : K=6 := by omega
    have mirror := sAd.2.2.2.1 2 (by omega)
    rw [six] at mirror
    change S 2=S 3 at mirror
    omega
  have runGuard := nongrowing_zero_four_neutral_run_guard
    L 2 B bAd (by omega) bFlat bTwo bThree (guards 3 (by omega))
    (by
      intro j lower upper
      have cases : j=4 ∨ j=5 := by omega
      rcases cases with rfl | rfl
      · exact bFour
      · exact bFive)
  have qLow6 : carry Q 6=0 := by
    simpa only [qFive,qLow5] using
      (folded_carry_transition Q W 5 (by omega) qAd.2.2.2.1).1
  exact ⟨sourceRoomSeven,runGuard.1,runGuard.2.1,runGuard.2.2.1,qLow6⟩

theorem supplied_source_nine_seventeen_five_zero_impossible
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17)
    (five : S 4=5) (zero : S 5=0) :
    False := by
  have boundary := supplied_source_nine_seventeen_five_zero_boundary
    K W L S P R Q B rows event nine seventeen five zero
  obtain ⟨sourceRoom,bLow6,_bHigh6,nextBHigh6,qLow6⟩ := boundary
  have seventh :=
    P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveZeroSeventhRestriction.supplied_source_nine_seventeen_five_zero_seventh
      K W L S P R Q B rows event nine seventeen five zero
  obtain ⟨_choices,_pSix,_rSix,qSix,bSix,_pHigh7,_rHigh7,
    _qHigh6,qHigh7,_nineCase,_eighteenCase⟩ := seventh
  obtain ⟨_sAd,_pAd,_rAd,qAd,bAd,width,nextWidth,_sGrow,_pFlat,
    _rFlat,qGrow,bFlat,_sp,_pr,_rq,qb,_sZero,_sOne,_pZero,_pOne,
    _rZero,_rOne,_qZero,_qOne,_pHigh,_rHigh,_guards,_nonlow,
    _restrictions⟩ := rows
  have bSevenLarge :=
    P196.Actual196NongrowthAdjacency.NongrowingFourteenNextGuard.nongrowing_fourteen_boundary_next_ge_fourteen
      L 6 B bAd (by omega) bFlat bSix bLow6 nextBHigh6
  have qLow7 : carry Q 7=0 := by
    simpa only [qSix,qLow6] using
      (folded_carry_transition Q W 6 (by omega) qAd.2.2.2.1).1
  have bSeventh := seventeenFiveZeroExitInterior[growing_row]
    W L Q B qAd nextWidth qGrow qb 7 (by decide) (by omega)
  rw [qLow7,qSix,qHigh7,Nat.add_zero] at bSeventh
  have residueBound : Q 7%10<10 := Nat.mod_lt _ (by decide)
  omega

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveZeroExclusion.supplied_source_nine_seventeen_five_zero_boundary
#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveZeroExclusion.supplied_source_nine_seventeen_five_zero_impossible

end P196.Actual196NongrowthAdjacency.SourceNineSeventeenFiveZeroExclusion
