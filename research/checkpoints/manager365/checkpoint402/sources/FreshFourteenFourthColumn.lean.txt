import P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter

/-!
SOURCE_ONLY_UNCOMPILED.
A fourth-column consumer of the supplied fresh14 actual history.
The original complete history and EntryHistoryData are retained first.
All cuts below are cuts of those actual rows. The existing second- and
third-column restriction is consumed without choosing new canonical rows.
The coefficient9 aliases and both terminal-third modes remain.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- The five genuine fourth-column values and both quotient equations. -/
structure FourthColumnCuts (L : Nat) (q : Nat → Nat) : Prop where
  room : 3<L
  valueBound : q 3≤18
  ordinaryBound : carry q 3≤1
  reflectedBound : carry q (L-3)≤1
  nextOrdinaryBound : carry q 4≤1
  nextReflectedBound : carry q (L-4)≤1
  ordinary : carry q 4=(q 3+carry q 3)/10
  reflected : carry q (L-3)=(q 3+carry q (L-4))/10

private theorem fourth_column_cuts
    (L : Nat) (q : Nat → Nat) (admissible : Admissible L q)
    (room : 3<L) : FourthColumnCuts L q := by
  have bits := carry_bounded q L admissible.2.2.1
  have step := folded_carry_transition q L 3 room admissible.2.2.2.1
  have index : L-1-3=L-4 := by omega
  rw [index] at step
  exact ⟨room,admissible.2.2.1 3 room,bits 3 (by omega),
    bits (L-3) (by omega),bits 4 (by omega),bits (L-4) (by omega),
    step.1,step.2⟩

/-- Every ordinary/reflected cut is named on the original actual row.
The six fourth cells and their third-column selector correlation are
retained together, including the growing reflected delay. -/
structure FreshFourteenFourthCells (b s r : Nat) : Prop where
  sourceRoom : 5≤ActualWidth b
  currentRoom : 6≤ActualWidth s
  sourceWidth : ActualWidth b+1=ActualWidth s
  nextWidth : ActualWidth s+1=ActualWidth r
  middleWidth : ActualWidth (b+1)=ActualWidth s
  vWidth : ActualWidth (s+1)=ActualWidth r
  xWidth : ActualWidth (s+2)=ActualWidth r
  yWidth : ActualWidth (s+3)=ActualWidth r
  sourceCuts : FourthColumnCuts (ActualWidth b) (ActualColumns b)
  middleCuts : FourthColumnCuts (ActualWidth s) (ActualColumns (b+1))
  currentCuts : FourthColumnCuts (ActualWidth s) (ActualColumns s)
  vCuts : FourthColumnCuts (ActualWidth r) (ActualColumns (s+1))
  xCuts : FourthColumnCuts (ActualWidth r) (ActualColumns (s+2))
  yCuts : FourthColumnCuts (ActualWidth r) (ActualColumns (s+3))
  sourceOrdinaryTwo : carry (ActualColumns b) 2=0
  sourceThird : ActualColumns b 2=2+9*carry (ActualColumns b) 3
  sourceDelay :
    extended (ActualColumns b) (ActualWidth b) (ActualWidth b-3)+
      carry (ActualColumns b) 3=
    2+carry (ActualColumns b) (ActualWidth b-3)
  sourceFourth :
    ActualColumns (b+1) 3=
      (ActualColumns b 3+carry (ActualColumns b) 3)%10+
      extended (ActualColumns b) (ActualWidth b) (ActualWidth b-3)
  middleOrdinaryThree : carry (ActualColumns (b+1)) 3=0
  currentThird :
    ActualColumns s 2=10+carry (ActualColumns (b+1)) (ActualWidth s-3)
  middleFourth :
    ActualColumns s 3=ActualColumns (b+1) 3%10+
      (ActualColumns (b+1) 3+
        carry (ActualColumns (b+1)) (ActualWidth s-4))%10
  currentOrdinaryThree : carry (ActualColumns s) 3=1
  currentReflectedTwo : carry (ActualColumns s) (ActualWidth s-2)=1
  currentDelay :
    extended (ActualColumns s) (ActualWidth s) (ActualWidth s-3)=
      carry (ActualColumns (b+1)) (ActualWidth s-3)+
      carry (ActualColumns s) (ActualWidth s-3)
  currentFourth :
    ActualColumns (s+1) 3=(ActualColumns s 3+1)%10+
      carry (ActualColumns (b+1)) (ActualWidth s-3)+
      carry (ActualColumns s) (ActualWidth s-3)
  vThird :
    ActualColumns (s+1) 2=8+
      carry (ActualColumns (b+1)) (ActualWidth s-3)
  vOrdinaryThree : carry (ActualColumns (s+1)) 3=0
  vReflectedThree : carry (ActualColumns (s+1)) (ActualWidth r-3)=0
  vFourth :
    ActualColumns (s+2) 3=2*ActualColumns (s+1) 3+
      carry (ActualColumns (s+1)) (ActualWidth r-4)
  xOrdinaryThree : carry (ActualColumns (s+2)) 3=1
  xFourth :
    ActualColumns (s+3) 3=(ActualColumns (s+2) 3+1)%10+
      (ActualColumns (s+2) 3+
        carry (ActualColumns (s+2)) (ActualWidth r-4))%10
  yOrdinaryThree : carry (ActualColumns (s+3)) 3=1
  yFourth :
    ActualColumns r 3=(ActualColumns (s+3) 3+1)%10+
      (ActualColumns (s+3) 3+
        carry (ActualColumns (s+3)) (ActualWidth r-4))%10
  selectorLower :
    carry (ActualColumns (b+1)) (ActualWidth s-3)≤
      carry (ActualColumns (s+2)) (ActualWidth r-3)+
      carry (ActualColumns (s+3)) (ActualWidth r-3)
  selectorUpper :
    carry (ActualColumns (s+2)) (ActualWidth r-3)+
      carry (ActualColumns (s+3)) (ActualWidth r-3)≤
    carry (ActualColumns (b+1)) (ActualWidth s-3)+1

/-- Fourth-column restrictions, with the whole supplied history first.
The source-fourth14 condition is not a contradiction: its exact surviving
actual correlation is stated in the final implication. -/
def FreshFourteenFourthData (b s r W : Nat) : Prop :=
  FreshFourteenActualColumnsHistory b s r W ∧ EntryHistoryData r ∧
  FreshFourteenFourthCells b s r ∧
  (ActualColumns s 2=10 →
    ActualColumns (b+1) 3≤7 ∧ 2≤ActualColumns s 3 ∧
    (ActualColumns s 3≤6 ∨ (9≤ActualColumns s 3 ∧ ActualColumns s 3≤15)) ∧
    (ActualColumns b 3≤5 ∨ (9≤ActualColumns b 3 ∧ ActualColumns b 3≤14)) ∧
    (ActualColumns b 3=9 → carry (ActualColumns b) 3=1) ∧
    ActualColumns (s+1) 3≤7) ∧
  (ActualColumns s 2=11 →
    9≤ActualColumns (b+1) 3 ∧ ActualColumns (b+1) 3≤12 ∧
    (ActualColumns s 3≤5 ∨ ActualColumns s 3=9) ∧
    ((7≤ActualColumns b 3 ∧ ActualColumns b 3≤9) ∨
      (16≤ActualColumns b 3 ∧ ActualColumns b 3≤18)) ∧
    (ActualColumns b 3=9 → carry (ActualColumns b) 3=0) ∧
    (ActualColumns s 3=9 →
      carry (ActualColumns s) (ActualWidth s-3)=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      ActualColumns (b+1) 3=9 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1) ∧
    2≤ActualColumns (s+1) 3) ∧
  (ActualColumns b 3=14 →
    ActualColumns s 2=10 ∧ ActualColumns (b+1) 3=7 ∧
    ActualColumns s 3=14+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
    ActualColumns (s+1) 3=6+carry (ActualColumns (b+1)) (ActualWidth s-4) ∧
    carry (ActualColumns (s+2)) (ActualWidth r-3)=1 ∧
    carry (ActualColumns (s+3)) (ActualWidth r-3)=0 ∧
    ActualColumns r 2=9)

theorem supplied_fresh_fourteen_fourth
    (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) :
    FreshFourteenFourthData b s r W := by
  have retained := supplied
  obtain ⟨origin,entry,columns,_outer,d,e,f,_core,_dColumns,_eColumns,_fColumns,
    widthBE,widthEU,roomB,roomU,_uSecond,_uThirdCases,_uHigh,uLow2,
    a,n,z,aBit,_nBit,zBit,aWord,eWord,_uWord,_flatTrace,_growTrace,
    _previousCut,_followingCut,_lowerCut,uTwo,_lastReverse⟩ := supplied
  obtain ⟨clock,bHead,eHead,bGrowing,eFlat,_originWidth⟩ := origin
  obtain ⟨route,_vSecond,_vInner,_xSecond,_xInner,_ySecond,_yInner,_entryCases⟩ := entry
  obtain ⟨time,_uHead,_vHead,_xHead,_yHead,_sHead,uGrowing,vFlat,xFlat,yFlat,
    _vOuter,_xOuter,_yOuter,widthR⟩ := route
  obtain ⟨_oldRoom,widthNK,_widthKW,_sourceSecond,_vThirdCases,uThirdEq,
    uLowerThird,uDelayedThird,_uReflectedBound,_uNextReflectedBound,_uModes,
    vOrd3,vRef3,xOrd3,yOrd3,_xThirdEq,yThirdEq,sThirdEq,
    _pThirdEq,_sOrd3,_sRef2,_pLower,_pUpper,sThirdCases⟩ := columns
  have sourceWidth : ActualWidth b+1=ActualWidth s := by omega
  have aZero : ActualColumns b 0=14 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) aWord
  have aOne : ActualColumns b 1=3 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) aWord
  have aTwo : ActualColumns b 2=2+9*a :=
    congrArg (fun xs : List Nat => xs.getD 2 0) aWord
  have eZero : ActualColumns (b+1) 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) eWord
  have eOne : ActualColumns (b+1) 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) eWord
  have eTwo : ActualColumns (b+1) 2=5 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) eWord
  have aLow2 : carry (ActualColumns b) 2=0 := by
    change (ActualColumns b 1+(ActualColumns b 0+0)/10)/10=0
    rw [aOne,aZero]
  have aLow3 : carry (ActualColumns b) 3=a := by
    change (ActualColumns b 2+carry (ActualColumns b) 2)/10=a
    rw [aTwo,aLow2]
    omega
  have actualSourceThird :
      ActualColumns b 2=2+9*carry (ActualColumns b) 3 := by
    rw [aLow3,aTwo]
  have eLow2 : carry (ActualColumns (b+1)) 2=0 := by
    change (ActualColumns (b+1) 1+(ActualColumns (b+1) 0+0)/10)/10=0
    rw [eOne,eZero]
  have eLow3 : carry (ActualColumns (b+1)) 3=0 := by
    change (ActualColumns (b+1) 2+carry (ActualColumns (b+1)) 2)/10=0
    rw [eTwo,eLow2]
  have uLow3 : carry (ActualColumns s) 3=1 := by
    change (ActualColumns s 2+carry (ActualColumns s) 2)/10=1
    rw [uTwo,uLow2]
    omega
  have uRef2 : carry (ActualColumns s) (ActualWidth s-2)=1 := by omega
  have vTwo : ActualColumns (s+1) 2=8+z := by omega

  have aAd := history.2.1 b (by omega)
  have eAd := history.2.1 (b+1) (by omega)
  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  have aMap := history.2.2.1 b (by omega)
  have eMap := history.2.2.1 (b+1) (by omega)
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  have yMap := history.2.2.1 (s+3) (by omega)
  change carry (ActualColumns b) (ActualWidth b)=1 at bGrowing
  change carry (ActualColumns (b+1)) (ActualWidth (b+1))=0 at eFlat
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  change carry (ActualColumns (s+1)) (ActualWidth (s+1))=0 at vFlat
  change carry (ActualColumns (s+2)) (ActualWidth (s+2))=0 at xFlat
  change carry (ActualColumns (s+3)) (ActualWidth (s+3))=0 at yFlat
  have eTime : (b+1)+1=s := by omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have rTime : (s+3)+1=r := by omega
  have vWidth : ActualWidth (s+1)=ActualWidth r := by
    have step := uMap.1
    rw [nextWidth,uGrowing] at step
    simp only [Nat.one_ne_zero,if_false] at step
    omega
  have xWidth : ActualWidth (s+2)=ActualWidth r := by
    have step := vMap.1
    rw [xTime,nextWidth,vFlat] at step
    simp only [if_true] at step
    omega
  have yWidth : ActualWidth (s+3)=ActualWidth r := by
    have step := xMap.1
    rw [yTime,nextWidth,xFlat] at step
    simp only [if_true] at step
    omega
  have ae : ∀ j,j<ActualWidth s →
      nextColumns (ActualColumns b) (ActualWidth b) j=ActualColumns (b+1) j := by
    intro j inside
    exact (aMap.2 j (by simpa only [widthEU] using inside)).symm
  have eu : ∀ j,j<ActualWidth s →
      nextColumns (ActualColumns (b+1)) (ActualWidth s) j=ActualColumns s j := by
    intro j inside
    have step := eMap.2 j (by simpa only [eTime] using inside)
    rw [eTime,widthEU] at step
    exact step.symm
  have uv : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns s) (ActualWidth s) j=ActualColumns (s+1) j := by
    intro j inside
    exact (uMap.2 j (by omega)).symm
  have vx : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns (s+1)) (ActualWidth r) j=ActualColumns (s+2) j := by
    intro j inside
    have step := vMap.2 j (by simpa only [xTime,xWidth] using inside)
    rw [xTime,vWidth] at step
    exact step.symm
  have xy : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns (s+2)) (ActualWidth r) j=ActualColumns (s+3) j := by
    intro j inside
    have step := xMap.2 j (by simpa only [yTime,yWidth] using inside)
    rw [yTime,xWidth] at step
    exact step.symm
  have ys : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns (s+3)) (ActualWidth r) j=ActualColumns r j := by
    intro j inside
    have step := yMap.2 j (by simpa only [rTime] using inside)
    rw [rTime,yWidth] at step
    exact step.symm
  rw [widthEU] at eAd eFlat
  rw [vWidth] at vAd vFlat
  rw [xWidth] at xAd xFlat
  rw [yWidth] at yAd yFlat
  have cutsA := fourth_column_cuts (ActualWidth b) (ActualColumns b) aAd (by omega)
  have cutsE := fourth_column_cuts (ActualWidth s) (ActualColumns (b+1)) eAd (by omega)
  have cutsU := fourth_column_cuts (ActualWidth s) (ActualColumns s) uAd (by omega)
  have cutsV := fourth_column_cuts (ActualWidth r) (ActualColumns (s+1)) vAd (by omega)
  have cutsX := fourth_column_cuts (ActualWidth r) (ActualColumns (s+2)) xAd (by omega)
  have cutsY := fourth_column_cuts (ActualWidth r) (ActualColumns (s+3)) yAd (by omega)
  have aBound := cutsA.valueBound
  have aOrdBit := cutsA.ordinaryBound
  have aRefBit := cutsA.reflectedBound
  have aNextRefBit := cutsA.nextReflectedBound
  have aRefEq := cutsA.reflected
  have eBound := cutsE.valueBound
  have eRefBit := cutsE.reflectedBound
  have eNextRefBit := cutsE.nextReflectedBound
  have eRefEq := cutsE.reflected
  have uBound := cutsU.valueBound
  have uRefBit := cutsU.reflectedBound
  have uNextRefBit := cutsU.nextReflectedBound
  have uRefEq := cutsU.reflected
  have vBound := cutsV.valueBound
  have vNextRefBit := cutsV.nextReflectedBound
  have vRefEq := cutsV.reflected
  have xBound := cutsX.valueBound
  have xRefBit := cutsX.reflectedBound
  have xNextRefBit := cutsX.nextReflectedBound
  have xRefEq := cutsX.reflected
  have yBound := cutsY.valueBound
  have yRefBit := cutsY.reflectedBound
  have yNextRefBit := cutsY.nextReflectedBound
  have yRefEq := cutsY.reflected

  have aIndex : ActualWidth b-1-2=ActualWidth b-3 := by omega
  have eIndex2 : ActualWidth s-1-2=ActualWidth s-3 := by omega
  have eIndex3 : ActualWidth s-1-3=ActualWidth s-4 := by omega
  have kIndex3 : ActualWidth r-1-3=ActualWidth r-4 := by omega
  have aDelay := folded_delay_update (ActualColumns b) (ActualWidth b) 2
    (by omega) aAd.2.2.2.1
  rw [aIndex] at aDelay
  have aDelayBalance :
      extended (ActualColumns b) (ActualWidth b) (ActualWidth b-3)+
        carry (ActualColumns b) 3=
      2+carry (ActualColumns b) (ActualWidth b-3) := by
    rw [aTwo] at aDelay
    rw [aLow3]
    omega
  have aFourth := folded_emission_overflow (ActualColumns b) (ActualWidth b) 3
    (by omega) bGrowing
  rw [ae 3 (by omega)] at aFourth
  have eThird := folded_emission_no_overflow (ActualColumns (b+1))
    (ActualWidth s) 2 (by omega) eAd.2.2.2.1 eFlat
  rw [eu 2 (by omega),eIndex2,eTwo,eLow2] at eThird
  have eActualZ : carry (ActualColumns (b+1)) (ActualWidth s-3)=z := by omega
  have actualCurrentThird :
      ActualColumns s 2=10+carry (ActualColumns (b+1)) (ActualWidth s-3) := by
    rw [eActualZ,uTwo]
  have eFourth := folded_emission_no_overflow (ActualColumns (b+1))
    (ActualWidth s) 3 (by omega) eAd.2.2.2.1 eFlat
  rw [eu 3 (by omega),eIndex3,eLow3,Nat.add_zero] at eFourth
  have uDelay :
      extended (ActualColumns s) (ActualWidth s) (ActualWidth s-3)=
        carry (ActualColumns (b+1)) (ActualWidth s-3)+
        carry (ActualColumns s) (ActualWidth s-3) := by omega
  have uFourthRaw := folded_emission_overflow (ActualColumns s) (ActualWidth s) 3
    (by omega) uGrowing
  rw [uv 3 (by omega),uLow3,uDelay] at uFourthRaw
  have uFourth :
      ActualColumns (s+1) 3=(ActualColumns s 3+1)%10+
        carry (ActualColumns (b+1)) (ActualWidth s-3)+
        carry (ActualColumns s) (ActualWidth s-3) := by omega
  have actualVThird :
      ActualColumns (s+1) 2=8+
        carry (ActualColumns (b+1)) (ActualWidth s-3) := by omega
  have vFourthRaw := folded_emission_no_overflow (ActualColumns (s+1))
    (ActualWidth r) 3 (by omega) vAd.2.2.2.1 vFlat
  rw [vx 3 (by omega),kIndex3,vOrd3,Nat.add_zero] at vFourthRaw
  have vSmall : ActualColumns (s+1) 3+
      carry (ActualColumns (s+1)) (ActualWidth r-4)≤9 := by omega
  have vFourth :
      ActualColumns (s+2) 3=2*ActualColumns (s+1) 3+
        carry (ActualColumns (s+1)) (ActualWidth r-4) := by omega
  have xFourth := folded_emission_no_overflow (ActualColumns (s+2))
    (ActualWidth r) 3 (by omega) xAd.2.2.2.1 xFlat
  rw [xy 3 (by omega),kIndex3,xOrd3] at xFourth
  have yFourth := folded_emission_no_overflow (ActualColumns (s+3))
    (ActualWidth r) 3 (by omega) yAd.2.2.2.1 yFlat
  rw [ys 3 (by omega),kIndex3,yOrd3] at yFourth
  have selectorLower :
      carry (ActualColumns (b+1)) (ActualWidth s-3)≤
        carry (ActualColumns (s+2)) (ActualWidth r-3)+
        carry (ActualColumns (s+3)) (ActualWidth r-3) := by
    rcases sThirdCases with h | h | h | h | h | h <;> omega
  have selectorUpper :
      carry (ActualColumns (s+2)) (ActualWidth r-3)+
        carry (ActualColumns (s+3)) (ActualWidth r-3)≤
      carry (ActualColumns (b+1)) (ActualWidth s-3)+1 := by
    rcases sThirdCases with h | h | h | h | h | h <;> omega

  have physical : FreshFourteenFourthCells b s r :=
    ⟨roomB,roomU,sourceWidth,widthNK,widthEU,vWidth,xWidth,yWidth,
      cutsA,cutsE,cutsU,cutsV,cutsX,cutsY,aLow2,actualSourceThird,
      aDelayBalance,aFourth,eLow3,actualCurrentThird,eFourth,uLow3,uRef2,
      uDelay,uFourth,actualVThird,vOrd3,vRef3,vFourth,xOrd3,xFourth,
      yOrd3,yFourth,selectorLower,selectorUpper⟩

  have middleRange : 1≤ActualColumns (b+1) 3 ∧ ActualColumns (b+1) 3≤12 := by
    omega
  have zeroV (atTen : ActualColumns s 2=10) : ActualColumns (s+1) 3≤7 := by
    have zZero : carry (ActualColumns (b+1)) (ActualWidth s-3)=0 := by omega
    by_cases small : ActualColumns (s+1) 3≤7
    · exact small
    · have xLarge : 16≤ActualColumns (s+2) 3 := by omega
      have xOne : carry (ActualColumns (s+2)) (ActualWidth r-3)=1 := by omega
      have yLarge : 13≤ActualColumns (s+3) 3 := by omega
      have yOne : carry (ActualColumns (s+3)) (ActualWidth r-3)=1 := by omega
      omega
  have oneV (atEleven : ActualColumns s 2=11) : 2≤ActualColumns (s+1) 3 := by
    have zOne : carry (ActualColumns (b+1)) (ActualWidth s-3)=1 := by omega
    by_cases large : 2≤ActualColumns (s+1) 3
    · exact large
    · have xSmall : ActualColumns (s+2) 3≤3 := by omega
      have xZero : carry (ActualColumns (s+2)) (ActualWidth r-3)=0 := by omega
      have ySmall : ActualColumns (s+3) 3≤8 := by omega
      have yZero : carry (ActualColumns (s+3)) (ActualWidth r-3)=0 := by omega
      omega
  refine ⟨retained,history,physical,?_,?_,?_⟩
  · intro atTen
    have vLimit := zeroV atTen
    have zZero : carry (ActualColumns (b+1)) (ActualWidth s-3)=0 := by omega
    have eLimit : ActualColumns (b+1) 3≤7 := by omega
    have uPositive : 2≤ActualColumns s 3 := by omega
    have uRange :
        ActualColumns s 3≤6 ∨ (9≤ActualColumns s 3 ∧ ActualColumns s 3≤15) := by
      omega
    have aRange :
        ActualColumns b 3≤5 ∨ (9≤ActualColumns b 3 ∧ ActualColumns b 3≤14) := by
      omega
    have aNine : ActualColumns b 3=9 → carry (ActualColumns b) 3=1 := by
      intro nine
      omega
    exact ⟨eLimit,uPositive,uRange,aRange,aNine,vLimit⟩
  · intro atEleven
    have vLimit := oneV atEleven
    have zOne : carry (ActualColumns (b+1)) (ActualWidth s-3)=1 := by omega
    have eLimit : 9≤ActualColumns (b+1) 3 := by omega
    have uRange : ActualColumns s 3≤5 ∨ ActualColumns s 3=9 := by omega
    have aRange :
        (7≤ActualColumns b 3 ∧ ActualColumns b 3≤9) ∨
        (16≤ActualColumns b 3 ∧ ActualColumns b 3≤18) := by omega
    have aNine : ActualColumns b 3=9 → carry (ActualColumns b) 3=0 := by
      intro nine
      omega
    have uNine : ActualColumns s 3=9 →
        carry (ActualColumns s) (ActualWidth s-3)=1 ∧
        carry (ActualColumns s) (ActualWidth s-4)=1 ∧
        ActualColumns (b+1) 3=9 ∧
        carry (ActualColumns (b+1)) (ActualWidth s-4)=1 := by
      intro nine
      omega
    exact ⟨eLimit,middleRange.2,uRange,aRange,aNine,uNine,vLimit⟩
  · intro sourceFourteen
    have middleSeven : ActualColumns (b+1) 3=7 := by omega
    have zZero : carry (ActualColumns (b+1)) (ActualWidth s-3)=0 := by omega
    have currentTen : ActualColumns s 2=10 := by omega
    have currentFourth :
        ActualColumns s 3=14+carry (ActualColumns (b+1)) (ActualWidth s-4) := by
      omega
    have currentReflected : carry (ActualColumns s) (ActualWidth s-3)=1 := by omega
    have nextFourth :
        ActualColumns (s+1) 3=6+carry (ActualColumns (b+1)) (ActualWidth s-4) := by
      omega
    have xOne : carry (ActualColumns (s+2)) (ActualWidth r-3)=1 := by omega
    have yZero : carry (ActualColumns (s+3)) (ActualWidth r-3)=0 := by omega
    have headElevenThird : ActualColumns r 2=9 := by omega
    exact ⟨currentTen,middleSeven,currentFourth,nextFourth,xOne,yZero,headElevenThird⟩

#print axioms FourthColumnCuts
#print axioms FreshFourteenFourthCells
#print axioms FreshFourteenFourthData
#print axioms supplied_fresh_fourteen_fourth

end P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
