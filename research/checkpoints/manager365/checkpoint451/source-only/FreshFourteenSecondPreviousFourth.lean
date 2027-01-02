import P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn

/-!
SOURCE_ONLY_UNCOMPILED.
The next earlier actual row is taken from the same EntryHistoryData.
Its growing mode is excluded by the joint target head7/second1 cells.
Both fresh14 third branches and both fourth-coefficient9 aliases remain.
No prefix rank, fresh occurrence, canonical selection or width search is used.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- The entire next earlier actual row, not independently selected ports. -/
structure FreshFourteenSecondPreviousAt (b : Nat) : Prop where
  age : 2≤b
  clock : b-2+1=b-1
  width : ActualWidth (b-2)=ActualWidth b
  room : 5≤ActualWidth b
  admissible : Admissible (ActualWidth b) (ActualColumns (b-2))
  growth : ActualGrowth (b-2)=0
  flat : carry (ActualColumns (b-2)) (ActualWidth b)=0
  map : ∀ j,j<ActualWidth b →
    nextColumns (ActualColumns (b-2)) (ActualWidth b) j=ActualColumns (b-1) j
  prefix : wordPrefix (ActualColumns (b-2)) 3=
    [3,10,15+2*carry (ActualColumns b) 3]
  ordinaryOne : carry (ActualColumns (b-2)) 1=0
  ordinaryTwo : carry (ActualColumns (b-2)) 2=1
  ordinaryThree : carry (ActualColumns (b-2)) 3=1
  reflectedOne : carry (ActualColumns (b-2)) (ActualWidth b-1)=1
  reflectedTwo : carry (ActualColumns (b-2)) (ActualWidth b-2)=1
  reflectedThree : carry (ActualColumns (b-2)) (ActualWidth b-3)=0
  fourthCuts : FourthColumnCuts (ActualWidth b) (ActualColumns (b-2))
  fourth :
    ActualColumns (b-1) 3=(ActualColumns (b-2) 3+1)%10+
      (ActualColumns (b-2) 3+
        carry (ActualColumns (b-2)) (ActualWidth b-4))%10

/-- Whole 4b5 first. The regular fourth relation retains both reflected
cuts; coefficient9 retains its separate actual terminal-mode correlation. -/
def FreshFourteenSecondPreviousData (b s r W : Nat) : Prop :=
  FreshFourteenEarlierFourthData b s r W ∧
  FreshFourteenSecondPreviousAt b ∧
  ActualColumns (b-2) 3+
    carry (ActualColumns (b-2)) (ActualWidth b-4)≤9 ∧
  ((ActualColumns (b-2) 3≤8 ∧
      ActualColumns (b-1) 3=2*ActualColumns (b-2) 3+1+
        carry (ActualColumns (b-2)) (ActualWidth b-4) ∧
      carry (ActualColumns (b-2)) 4=0) ∨
    (ActualColumns (b-2) 3=9 ∧
      carry (ActualColumns (b-2)) (ActualWidth b-4)=0 ∧
      ActualColumns (b-1) 3=9 ∧
      carry (ActualColumns (b-2)) 4=1)) ∧
  (ActualColumns b 2=2 →
    wordPrefix (ActualColumns (b-2)) 3=[3,10,15] ∧
    ((ActualColumns (b-2) 3≤4 ∧
       2*ActualColumns (b-2) 3+
         carry (ActualColumns (b-2)) (ActualWidth b-4)+
         carry (ActualColumns (b-1)) (ActualWidth b-4)≤8) ∨
     (ActualColumns (b-2) 3=9 ∧
       carry (ActualColumns (b-2)) (ActualWidth b-4)=0 ∧
       carry (ActualColumns (b-1)) (ActualWidth b-4)=0 ∧
       ActualColumns b 3=9 ∧ ActualColumns s 2=11))) ∧
  (ActualColumns b 2=11 →
    wordPrefix (ActualColumns (b-2)) 3=[3,10,17] ∧
    ((4≤ActualColumns (b-2) 3 ∧ ActualColumns (b-2) 3≤8 ∧
       8≤2*ActualColumns (b-2) 3+
         carry (ActualColumns (b-2)) (ActualWidth b-4)+
         carry (ActualColumns (b-1)) (ActualWidth b-4)) ∨
     (ActualColumns (b-2) 3=9 ∧
       carry (ActualColumns (b-2)) (ActualWidth b-4)=0 ∧
       carry (ActualColumns (b-1)) (ActualWidth b-4)=1 ∧
       ActualColumns b 3=0 ∧ ActualColumns s 2=10)))

theorem supplied_fresh_fourteen_second_previous
    (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) :
    FreshFourteenSecondPreviousData b s r W := by
  have held := supplied_fresh_fourteen_earlier_fourth b s r W supplied history
  have previous : FreshFourteenPreviousFourthAt b := held.2.1
  have physical : FreshFourteenFourthCells b s r := held.1.2.2.1
  have room := previous.room
  have clock : s=b+2 := supplied.1.1
  have time : r=s+4 := supplied.2.1.1.1
  have currentThird := physical.sourceThird
  have currentBit := physical.sourceCuts.ordinaryBound
  have pHead : ActualColumns (b-1) 0=7 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) previous.prefix
  have pSecond : ActualColumns (b-1) 1=1 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) previous.prefix
  have pThird : ActualColumns (b-1) 2=11+4*carry (ActualColumns b) 3 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) previous.prefix
  have age : 2≤b := by
    by_cases zero : b-1=0
    · have bad := previous.width
      rw [zero] at bad
      change 3=ActualWidth b at bad
      omega
    · omega
  have previousTime : b-2+1=b-1 := by omega
  have earlierAd := history.2.1 (b-2) (by omega)
  have earlierMap := history.2.2.1 (b-2) (by omega)
  have endBit := carry_bounded (ActualColumns (b-2)) (ActualWidth (b-2))
    earlierAd.2.2.1 (ActualWidth (b-2)) (Nat.le_refl _)
  have earlierFlat :
      carry (ActualColumns (b-2)) (ActualWidth (b-2))=0 := by
    by_cases flat : carry (ActualColumns (b-2)) (ActualWidth (b-2))=0
    · exact flat
    · have growing : carry (ActualColumns (b-2)) (ActualWidth (b-2))=1 := by omega
      have growingWidth : ActualWidth (b-2)+1=ActualWidth b := by
        have equation := earlierMap.1
        rw [previousTime,previous.width,nextWidth,growing] at equation
        simp only [show (1 : Nat)≠0 by omega,if_false] at equation
        exact equation.symm
      have sourceRoom : 1<ActualWidth (b-2) := by omega
      have coefficient := earlierAd.2.2.1 0 (by omega)
      have reverseBit := carry_bounded (ActualColumns (b-2)) (ActualWidth (b-2))
        earlierAd.2.2.1 (ActualWidth (b-2)-1) (by omega)
      have zeroCuts := folded_carry_transition (ActualColumns (b-2))
        (ActualWidth (b-2)) 0 (by omega) earlierAd.2.2.2.1
      have reverse :
          1=(ActualColumns (b-2) 0+
            carry (ActualColumns (b-2)) (ActualWidth (b-2)-1))/10 := by
        simpa only [Nat.sub_zero,growing] using zeroCuts.2
      have zeroEmission := folded_emission_overflow (ActualColumns (b-2))
        (ActualWidth (b-2)) 0 (by omega) growing
      have actualZero := earlierMap.2 0
        (by simpa only [previousTime,previous.width] using
          (show 0<ActualWidth b by omega))
      rw [previousTime] at actualZero
      have delayZero :
          extended (ActualColumns (b-2)) (ActualWidth (b-2))
            (ActualWidth (b-2))=1 := by
        simp only [extended,Nat.lt_irrefl,if_false,growing]
      have headEquation :
          ActualColumns (b-1) 0=ActualColumns (b-2) 0%10+1 := by
        simpa only [←actualZero,Nat.sub_zero,carry,Nat.add_zero,delayZero]
          using zeroEmission
      have headSixteen : ActualColumns (b-2) 0=16 := by omega
      have ordinaryOne : carry (ActualColumns (b-2)) 1=1 := by
        change (ActualColumns (b-2) 0+0)/10=1
        rw [headSixteen]
      have delayOne := folded_delay_update (ActualColumns (b-2))
        (ActualWidth (b-2)) 0 (by omega) earlierAd.2.2.2.1
      have oneEmission := folded_emission_overflow (ActualColumns (b-2))
        (ActualWidth (b-2)) 1 sourceRoom growing
      have actualOne := earlierMap.2 1
        (by simpa only [previousTime,previous.width] using
          (show 1<ActualWidth b by omega))
      rw [previousTime] at actualOne
      have secondEquation :
          ActualColumns (b-1) 1=
            (ActualColumns (b-2) 1+1)%10+
            (ActualColumns (b-2) 0+
              carry (ActualColumns (b-2)) (ActualWidth (b-2)-1))%10 := by
        simpa only [←actualOne,ordinaryOne,delayOne,Nat.sub_zero]
          using oneEmission
      omega
  have earlierGrowth : ActualGrowth (b-2)=0 := earlierFlat
  have sameWidth : ActualWidth (b-2)=ActualWidth b := by
    have equation := earlierMap.1
    rw [previousTime,previous.width,nextWidth,earlierFlat] at equation
    simp only [if_true] at equation
    exact equation.symm
  have map : ∀ j,j<ActualWidth b →
      nextColumns (ActualColumns (b-2)) (ActualWidth b) j=ActualColumns (b-1) j := by
    intro j inside
    have equation := earlierMap.2 j
      (by simpa only [previousTime,previous.width] using inside)
    rw [previousTime,sameWidth] at equation
    exact equation.symm
  rw [sameWidth] at earlierAd earlierFlat
  have bits := carry_bounded (ActualColumns (b-2)) (ActualWidth b) earlierAd.2.2.1
  have bitOne := bits (ActualWidth b-1) (by omega)
  have bitTwo := bits (ActualWidth b-2) (by omega)
  have bitThree := bits (ActualWidth b-3) (by omega)
  have firstBound := earlierAd.2.2.1 0 (by omega)
  have secondBound := earlierAd.2.2.1 1 (by omega)
  have thirdBound := earlierAd.2.2.1 2 (by omega)
  have ordinaryZero : carry (ActualColumns (b-2)) 0=0 := rfl
  have zeroCuts := folded_carry_transition (ActualColumns (b-2)) (ActualWidth b)
    0 (by omega) earlierAd.2.2.2.1
  have reflectedZero :
      carry (ActualColumns (b-2)) (ActualWidth b)=
        (ActualColumns (b-2) 0+
          carry (ActualColumns (b-2)) (ActualWidth b-1))/10 := by
    simpa only [Nat.sub_zero] using zeroCuts.2
  have zeroEmission := folded_emission_no_overflow (ActualColumns (b-2))
    (ActualWidth b) 0 (by omega) earlierAd.2.2.2.1 earlierFlat
  have emittedZero :
      ActualColumns (b-1) 0=ActualColumns (b-2) 0%10+
        (ActualColumns (b-2) 0+
          carry (ActualColumns (b-2)) (ActualWidth b-1))%10 := by
    simpa only [map 0 (by omega),ordinaryZero,Nat.add_zero,Nat.sub_zero] using zeroEmission
  have first : ActualColumns (b-2) 0=3 := by omega
  have reflectedOne : carry (ActualColumns (b-2)) (ActualWidth b-1)=1 := by omega
  have ordinaryOne : carry (ActualColumns (b-2)) 1=0 := by
    change (ActualColumns (b-2) 0+0)/10=0
    rw [first]
  have indexOne : ActualWidth b-1-1=ActualWidth b-2 := by omega
  have indexTwo : ActualWidth b-1-2=ActualWidth b-3 := by omega
  have indexThree : ActualWidth b-1-3=ActualWidth b-4 := by omega
  have oneCuts := folded_carry_transition (ActualColumns (b-2)) (ActualWidth b)
    1 (by omega) earlierAd.2.2.2.1
  rw [indexOne] at oneCuts
  have reflectedOneEquation := oneCuts.2
  have oneEmission := folded_emission_no_overflow (ActualColumns (b-2))
    (ActualWidth b) 1 (by omega) earlierAd.2.2.2.1 earlierFlat
  have emittedOne :
      ActualColumns (b-1) 1=ActualColumns (b-2) 1%10+
        (ActualColumns (b-2) 1+
          carry (ActualColumns (b-2)) (ActualWidth b-2))%10 := by
    simpa only [map 1 (by omega),ordinaryOne,Nat.add_zero,indexOne] using oneEmission
  have second : ActualColumns (b-2) 1=10 := by omega
  have reflectedTwo : carry (ActualColumns (b-2)) (ActualWidth b-2)=1 := by omega
  have ordinaryTwo : carry (ActualColumns (b-2)) 2=1 := by
    change (ActualColumns (b-2) 1+carry (ActualColumns (b-2)) 1)/10=1
    rw [second,ordinaryOne]
  have twoCuts := folded_carry_transition (ActualColumns (b-2)) (ActualWidth b)
    2 (by omega) earlierAd.2.2.2.1
  rw [indexTwo] at twoCuts
  have reflectedTwoEquation := twoCuts.2
  have twoEmission := folded_emission_no_overflow (ActualColumns (b-2))
    (ActualWidth b) 2 (by omega) earlierAd.2.2.2.1 earlierFlat
  have emittedTwo :
      ActualColumns (b-1) 2=(ActualColumns (b-2) 2+1)%10+
        (ActualColumns (b-2) 2+
          carry (ActualColumns (b-2)) (ActualWidth b-3))%10 := by
    simpa only [map 2 (by omega),ordinaryTwo,indexTwo] using twoEmission
  have third :
      ActualColumns (b-2) 2=15+2*carry (ActualColumns b) 3 := by
    rcases (show carry (ActualColumns b) 3=0 ∨ carry (ActualColumns b) 3=1 by omega) with zero | one <;> omega
  have reflectedThree : carry (ActualColumns (b-2)) (ActualWidth b-3)=0 := by omega
  have ordinaryThree : carry (ActualColumns (b-2)) 3=1 := by
    change (ActualColumns (b-2) 2+carry (ActualColumns (b-2)) 2)/10=1
    rw [third,ordinaryTwo]
    omega
  have rowPrefix : wordPrefix (ActualColumns (b-2)) 3=
      [3,10,15+2*carry (ActualColumns b) 3] := by
    change [ActualColumns (b-2) 0,ActualColumns (b-2) 1,ActualColumns (b-2) 2]=_
    rw [first,second,third]
  have threeCuts := folded_carry_transition (ActualColumns (b-2)) (ActualWidth b)
    3 (by omega) earlierAd.2.2.2.1
  rw [indexThree] at threeCuts
  have cuts : FourthColumnCuts (ActualWidth b) (ActualColumns (b-2)) :=
    ⟨by omega,earlierAd.2.2.1 3 (by omega),bits 3 (by omega),
      bits (ActualWidth b-3) (by omega),bits 4 (by omega),
      bits (ActualWidth b-4) (by omega),threeCuts.1,threeCuts.2⟩
  have fourthBound := cuts.valueBound
  have fourthBit := cuts.nextReflectedBound
  have fourthReflected := cuts.reflected
  have fourthOrdinary := cuts.ordinary
  have threeEmission := folded_emission_no_overflow (ActualColumns (b-2))
    (ActualWidth b) 3 (by omega) earlierAd.2.2.2.1 earlierFlat
  have fourth :
      ActualColumns (b-1) 3=(ActualColumns (b-2) 3+1)%10+
        (ActualColumns (b-2) 3+
          carry (ActualColumns (b-2)) (ActualWidth b-4))%10 := by
    simpa only [map 3 (by omega),ordinaryThree,indexThree] using threeEmission
  have next : FreshFourteenSecondPreviousAt b :=
    ⟨age,previousTime,sameWidth,room,earlierAd,earlierGrowth,earlierFlat,
      map,rowPrefix,ordinaryOne,ordinaryTwo,ordinaryThree,reflectedOne,reflectedTwo,
      reflectedThree,cuts,fourth⟩
  have sumBound :
      ActualColumns (b-2) 3+
        carry (ActualColumns (b-2)) (ActualWidth b-4)≤9 := by omega
  have alternatives :
      (ActualColumns (b-2) 3≤8 ∧
        ActualColumns (b-1) 3=2*ActualColumns (b-2) 3+1+
          carry (ActualColumns (b-2)) (ActualWidth b-4) ∧
        carry (ActualColumns (b-2)) 4=0) ∨
      (ActualColumns (b-2) 3=9 ∧
        carry (ActualColumns (b-2)) (ActualWidth b-4)=0 ∧
        ActualColumns (b-1) 3=9 ∧
        carry (ActualColumns (b-2)) 4=1) := by
    by_cases small : ActualColumns (b-2) 3≤8
    · exact Or.inl ⟨small,by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega,by omega,by omega⟩
  have previousBit := previous.fourthCuts.nextReflectedBound
  have previousReverse := previous.fourthCuts.reflected
  have previousFourth := previous.fourth
  have previousReverseThree := previous.reflectedThree
  have terminalCases : ActualColumns s 2=10 ∨ ActualColumns s 2=11 := by
    have bit := physical.middleCuts.reflectedBound
    have equation := physical.currentThird
    omega
  refine ⟨held,next,sumBound,alternatives,?_,?_⟩
  · intro sourceTwo
    have alphaZero : carry (ActualColumns b) 3=0 := by omega
    have target := held.2.2.1 sourceTwo
    have upper := target.2.2.1
    have nextPrefix : wordPrefix (ActualColumns (b-2)) 3=[3,10,15] := by
      simpa only [alphaZero,Nat.mul_zero,Nat.add_zero] using rowPrefix
    refine ⟨nextPrefix,?_⟩
    rcases alternatives with regular | exceptional
    · exact Or.inl ⟨by omega,by omega⟩
    · have currentNine : ActualColumns b 3=9 := by omega
      have finalEleven : ActualColumns s 2=11 := by
        rcases terminalCases with ten | eleven
        · have contrary := (held.1.2.2.2.1 ten).2.2.2.2.1 currentNine
          omega
        · exact eleven
      exact Or.inr ⟨exceptional.1,exceptional.2.1,by omega,currentNine,finalEleven⟩
  · intro sourceEleven
    have alphaOne : carry (ActualColumns b) 3=1 := by omega
    have target := held.2.2.2 sourceEleven
    have lower := target.2.2.1
    have nextPrefix : wordPrefix (ActualColumns (b-2)) 3=[3,10,17] := by
      simpa only [alphaOne,Nat.mul_one] using rowPrefix
    refine ⟨nextPrefix,?_⟩
    rcases alternatives with regular | exceptional
    · exact Or.inl ⟨by omega,regular.1,by omega⟩
    · have currentZero : ActualColumns b 3=0 := by omega
      have finalTen : ActualColumns s 2=10 := by
        rcases terminalCases with ten | eleven
        · exact ten
        · have contrary := (held.1.2.2.2.2.1 eleven).2.2.2.1
          omega
      exact Or.inr ⟨exceptional.1,exceptional.2.1,by omega,currentZero,finalTen⟩

#print axioms FreshFourteenSecondPreviousAt
#print axioms FreshFourteenSecondPreviousData
#print axioms supplied_fresh_fourteen_second_previous

end P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth
