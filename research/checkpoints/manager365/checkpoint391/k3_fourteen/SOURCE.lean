import P196.Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME first interior witness is forced to index2 in the retained
14/5/11 entry corridor. Its actual pre-entry and P/R/Q correlations are
then retained explicitly. The 10/1/2/5/11 corridor and count1 remain open.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem growing_column
    (q : Nat → Nat) (A j : Nat) (admissible : Admissible A q)
    (positive : 0<j) (room : j<A) (growing : carry q A=1) :
    nextColumns q A j=
      (q j+carry q j)%10+(q (j-1)+carry q (A-j))%10 := by
  have delayed := folded_delay_update q A (j-1) (by omega)
    admissible.2.2.2.1
  have previous : j-1+1=j := by omega
  have reflected : A-1-(j-1)=A-j := by omega
  rw [previous,reflected] at delayed
  rw [folded_emission_overflow q A j room growing,delayed]

/-- Every displayed bit is the carry of the supplied physical row.
The six S/U/P alternatives and four P/R/Q alternatives share these cuts. -/
def FourteenEventStates
    (A K W : Nat) (T U S P R Q : Nat → Nat) : Prop :=
  carry U 2=1 ∧ carry U 3=1 ∧ carry U (K-2)=1 ∧
  carry S 2=0 ∧ carry S 3=S 2/10 ∧
  carry P 2=0 ∧ carry P 3=1 ∧ carry P (W-2)=1 ∧
  carry R 2=0 ∧ carry R 3=R 2/10 ∧ carry R (W-2)=1 ∧
  carry Q 2=1 ∧
  carry P (W-3)≤1 ∧ carry R (W-3)≤1 ∧
  ((S 2=7 ∧ U 2=13 ∧ carry U (K-3)=0 ∧
      carry S (K-2)=0 ∧ P 2=14) ∨
    (S 2=8 ∧ U 2=13 ∧ carry U (K-3)=1 ∧
      carry S (K-2)=0 ∧ P 2=15) ∨
    (S 2=9 ∧ U 2=14 ∧ carry U (K-3)=0 ∧
      P 2=16+carry S (K-2)) ∨
    (S 2=16 ∧ U 2=17 ∧ carry U (K-3)=1 ∧
      carry S (K-2)=1 ∧ P 2=14) ∨
    (S 2=17 ∧ U 2=18 ∧ carry U (K-3)=0 ∧
      carry S (K-2)=1 ∧ P 2=15) ∨
    (S 2=18 ∧ U 2=18 ∧ carry U (K-3)=1 ∧
      carry S (K-2)=1 ∧ P 2=16)) ∧
  ((U 2=13 ∨ U 2=14) →
    T 2+8=U 2+9*carry T (A-2) ∧
    carry T 3=carry T (A-2)) ∧
  (U 2=17 →
    (T 2=18 ∧ carry T (A-2)=1 ∧ carry T 3=1) ∨
    (T 1=8 ∧ carry T 2=0 ∧ T 2=9 ∧ carry T (A-2)=0 ∧
      carry T (A-3)=0 ∧ carry T 3=0)) ∧
  (U 2=18 →
    T 1=8 ∧ carry T 2=0 ∧ T 2=9 ∧ carry T (A-2)=1 ∧
    carry T (A-3)=1 ∧ carry T 3=0) ∧
  ((P 2=14 ∧ R 2=9 ∧ Q 2=9 ∧
      carry P (W-3)=1 ∧ carry R (W-3)=1) ∨
    (P 2=15 ∧ R 2=10+carry P (W-3) ∧
      Q 2=2*carry P (W-3)+carry R (W-3) ∧
      carry P (W-3)+carry R (W-3)≤1) ∨
    (P 2=16 ∧ R 2=12+carry P (W-3) ∧
      Q 2=4+2*carry P (W-3)+carry R (W-3)) ∨
    (P 2=17 ∧ R 2=14+carry P (W-3) ∧
      Q 2=8+2*carry P (W-3)+carry R (W-3) ∧
      1≤carry P (W-3)+carry R (W-3)))

private theorem fourteen_first_event_two
    (A K W L i : Nat) (T U S P R Q B : Nat → Nat)
    (tAdmissible : Admissible A T) (uAdmissible : Admissible K U)
    (width : A+1=K) (tGrowing : carry T A=1) (uFlat : carry U K=0)
    (mapT : ∀ j,j<K → nextColumns T A j=U j)
    (mapU : ∀ j,j<K → nextColumns U K j=S j)
    (uHead : U 0=5) (uSecond : U 1=13) (uReflected : carry U (K-2)=1)
    (source : (T 1=8 ∧ carry T 2=0) ∨ (T 1=17 ∧ carry T 2=1))
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q i) :
    i=2 := by
  by_cases atTwo : i=2
  · exact atTwo
  obtain ⟨sAdmissible,pAdmissible,rAdmissible,qAdmissible,bAdmissible,
    kWidth,wWidth,sGrowing,pFlat,rFlat,qGrowing,bFlat,mapS,mapP,mapR,mapQ,
    sHead,sSecond,pHead,pSecond,rHead,rSecond,qHead,qSecond,
    pOuter,rOuter,guards,nonlow,restrictions⟩ := rows
  obtain ⟨iLower,iRoom,center,even,prefix,sourcePrefix,pIn,pOut,rIn,rOut,
    qIn,pLower,pUpper,rLower,qUpper,pInner,rInner,pEquation,rEquation,
    qNotThree,qNotEight,pFifteen,pSeventeen⟩ := event
  have four : 4≤i := by omega
  have roomA : 4<A := by omega
  have roomK : 4<K := by omega
  have roomW : 4<W := by omega
  have tBits := carry_bounded T A tAdmissible.2.2.1
  have uBits := carry_bounded U K uAdmissible.2.2.1
  have sBits := carry_bounded S K sAdmissible.2.2.1
  have tBound2 := tAdmissible.2.2.1 2 (by omega)
  have tBound3 := tAdmissible.2.2.1 3 (by omega)
  have tBound4 := tAdmissible.2.2.1 4 roomA
  have uBound2 := uAdmissible.2.2.1 2 (by omega)
  have uBound3 := uAdmissible.2.2.1 3 (by omega)
  have uBound4 := uAdmissible.2.2.1 4 roomK
  have tRef2Bit := tBits (A-2) (by omega)
  have tRef3Bit := tBits (A-3) (by omega)
  have tRef4Bit := tBits (A-4) (by omega)
  have tRef5Bit := tBits (A-5) (by omega)
  have uRef3Bit := uBits (K-3) (by omega)
  have uRef4Bit := uBits (K-4) (by omega)
  have uRef5Bit := uBits (K-5) (by omega)
  have sRef4Bit := sBits (K-4) (by omega)
  have sRef5Bit := sBits (K-5) (by omega)
  have sLow3Bit := sBits 3 (by omega)
  have aIndex2 : A-1-2=A-3 := by omega
  have aIndex3 : A-1-3=A-4 := by omega
  have kIndex2 : K-1-2=K-3 := by omega
  have kIndex3 : K-1-3=K-4 := by omega
  have kIndex4 : K-1-4=K-5 := by omega
  have uLow1 : carry U 1=0 := by
    change (U 0+0)/10=0
    rw [uHead]
  have uLow2 : carry U 2=1 := by
    change (U 1+carry U 1)/10=1
    rw [uSecond,uLow1]
  have uCarry2 := folded_carry_transition U K 2 (by omega)
    uAdmissible.2.2.2.1
  have uCarry3 := folded_carry_transition U K 3 (by omega)
    uAdmissible.2.2.2.1
  have uCarry4 := folded_carry_transition U K 4 roomK
    uAdmissible.2.2.2.1
  rw [kIndex2] at uCarry2
  rw [kIndex3] at uCarry3
  rw [kIndex4] at uCarry4
  have tCarry2 := folded_carry_transition T A 2 (by omega)
    tAdmissible.2.2.2.1
  have tCarry3 := folded_carry_transition T A 3 (by omega)
    tAdmissible.2.2.2.1
  rw [aIndex2] at tCarry2
  rw [aIndex3] at tCarry3
  have uCell2 := folded_emission_no_overflow U K 2 (by omega)
    uAdmissible.2.2.2.1 uFlat
  have uCell3 := folded_emission_no_overflow U K 3 (by omega)
    uAdmissible.2.2.2.1 uFlat
  have uCell4 := folded_emission_no_overflow U K 4 roomK
    uAdmissible.2.2.2.1 uFlat
  rw [mapU 2 (by omega),kIndex2] at uCell2
  rw [mapU 3 (by omega),kIndex3] at uCell3
  rw [mapU 4 roomK,kIndex4] at uCell4
  have tCell2 := growing_column T A 2 tAdmissible (by omega) (by omega) tGrowing
  have tCell3 := growing_column T A 3 tAdmissible (by omega) (by omega) tGrowing
  have tCell4 := growing_column T A 4 tAdmissible (by omega) roomA tGrowing
  rw [mapT 2 (by omega)] at tCell2
  rw [mapT 3 (by omega)] at tCell3
  rw [mapT 4 roomK] at tCell4
  have sModes2 : S 2=2 ∨ S 2=11 :=
    (sourcePrefix 2 (by omega) (by omega)).2 (by decide)
  have sModes3 : S 3=7 ∨ S 3=16 :=
    (sourcePrefix 3 (by omega) (by omega)).1 (by decide)
  have tenPredecessor : U 2=10 →
      T 2=2+9*carry T (A-2) ∧ carry T 3=carry T (A-2) := by
    intro ten
    rcases source with ⟨first,low⟩ | ⟨first,low⟩ <;> omega
  have fifteenPredecessor : U 2=15 →
      T 2=7+9*carry T (A-2) ∧ carry T 3=carry T (A-2) := by
    intro fifteen
    rcases source with ⟨first,low⟩ | ⟨first,low⟩ <;> omega
  have secondEleven : S 2=11 := by
    rcases sModes2 with two | eleven
    · have middle : U 2=10 ∧ carry U (K-3)=1 ∧ carry U 3=1 := by omega
      have prior := tenPredecessor middle.1
      have delayedBound : (T 2+carry T (A-3))%10≤3 := by omega
      have currentBound := Nat.mod_lt (T 3+carry T 3) (by decide : 0<10)
      have upper : U 3≤12 := by omega
      have lower : 13≤U 3 := by omega
      omega
    · exact eleven
  have middle : U 2=15 ∧ carry U (K-3)=0 ∧ carry U 3=1 := by omega
  have prior := fifteenPredecessor middle.1
  have delayedLower : 6≤(T 2+carry T (A-3))%10 := by omega
  have thirdLower : 6≤U 3 := by omega
  have third : S 3=16 ∧ U 3=7 ∧ carry U (K-4)=1 ∧ carry U 4=0 := by omega
  have precedingThird :
      (T 3=0 ∧ carry T (A-3)=0 ∧ carry T 4=0) ∨
      (T 3=9 ∧ carry T (A-2)=1 ∧ carry T (A-3)=1 ∧
        carry T (A-4)=1 ∧ carry T 4=1) := by omega
  have fourthUpper : U 4≤10 := by
    have currentBound := Nat.mod_lt (T 4+carry T 4) (by decide : 0<10)
    rcases precedingThird with zero | nine <;> omega
  have fourthModes : S 4=0 ∨ S 4=1 ∨ S 4=9 := by omega
  have sCarry3 := folded_carry_transition S K 3 (by omega)
    sAdmissible.2.2.2.1
  have sCarry4 := folded_carry_transition S K 4 roomK
    sAdmissible.2.2.2.1
  rw [kIndex4] at sCarry4
  have sLow4 : carry S 4=1 := by omega
  have sCell4 := growing_column S K 4 sAdmissible (by omega) roomK sGrowing
  rw [mapS 4 roomW] at sCell4
  have pFourth : P 4≤8 := by omega
  by_cases same : i=4
  · rw [same] at pLower
    omega
  · have inside : 4<i := by omega
    have nine := (prefix 4 (by omega) inside).1
    omega

private theorem fourteen_event_states
    (A K W L : Nat) (T U S P R Q B : Nat → Nat)
    (tAdmissible : Admissible A T) (uAdmissible : Admissible K U)
    (width : A+1=K) (tGrowing : carry T A=1) (uFlat : carry U K=0)
    (mapT : ∀ j,j<K → nextColumns T A j=U j)
    (mapU : ∀ j,j<K → nextColumns U K j=S j)
    (uHead : U 0=5) (uSecond : U 1=13) (uReflected : carry U (K-2)=1)
    (source : (T 1=8 ∧ carry T 2=0) ∨ (T 1=17 ∧ carry T 2=1))
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2) :
    FourteenEventStates A K W T U S P R Q := by
  obtain ⟨sAdmissible,pAdmissible,rAdmissible,qAdmissible,bAdmissible,
    kWidth,wWidth,sGrowing,pFlat,rFlat,qGrowing,bFlat,mapS,mapP,mapR,mapQ,
    sHead,sSecond,pHead,pSecond,rHead,rSecond,qHead,qSecond,
    pOuter,rOuter,guards,nonlow,restrictions⟩ := rows
  obtain ⟨iLower,iRoom,center,even,prefix,sourcePrefix,pIn,pOut,rIn,rOut,
    qIn,pLower,pUpper,rLower,qUpper,pInner,rInner,pEquation,rEquation,
    qNotThree,qNotEight,pFifteen,pSeventeen⟩ := event
  have roomA : 2<A := by omega
  have roomK : 2<K := by omega
  have roomW : 2<W := by omega
  have tBits := carry_bounded T A tAdmissible.2.2.1
  have uBits := carry_bounded U K uAdmissible.2.2.1
  have sBits := carry_bounded S K sAdmissible.2.2.1
  have tBound := tAdmissible.2.2.1 2 roomA
  have uBound := uAdmissible.2.2.1 2 roomK
  have sBound := sAdmissible.2.2.1 2 roomK
  have tRefBit := tBits (A-2) (by omega)
  have tInnerBit := tBits (A-3) (by omega)
  have uInnerBit := uBits (K-3) (by omega)
  have sRefBit := sBits (K-2) (by omega)
  have sInnerBit := sBits (K-3) (by omega)
  have aIndex : A-1-2=A-3 := by omega
  have kIndex : K-1-2=K-3 := by omega
  have wIndex : W-1-2=W-3 := by omega
  rw [wIndex] at pInner rInner pEquation rEquation pFifteen pSeventeen
  have uLow1 : carry U 1=0 := by
    change (U 0+0)/10=0
    rw [uHead]
  have uLow2 : carry U 2=1 := by
    change (U 1+carry U 1)/10=1
    rw [uSecond,uLow1]
  have sLow1 : carry S 1=1 := by
    change (S 0+0)/10=1
    rw [sHead]
  have sLow2 : carry S 2=0 := by
    change (S 1+carry S 1)/10=0
    rw [sSecond,sLow1]
  have uCarry := folded_carry_transition U K 2 roomK uAdmissible.2.2.2.1
  have sCarry := folded_carry_transition S K 2 roomK sAdmissible.2.2.2.1
  have tCarry := folded_carry_transition T A 2 roomA tAdmissible.2.2.2.1
  have pCarry := folded_carry_transition P W 2 roomW pAdmissible.2.2.2.1
  have rCarry := folded_carry_transition R W 2 roomW rAdmissible.2.2.2.1
  rw [kIndex] at uCarry sCarry
  rw [aIndex] at tCarry
  have uCell := folded_emission_no_overflow U K 2 roomK
    uAdmissible.2.2.2.1 uFlat
  rw [mapU 2 roomK,kIndex] at uCell
  have tCell := growing_column T A 2 tAdmissible (by omega) roomA tGrowing
  rw [mapT 2 roomK] at tCell
  have sCell := growing_column S K 2 sAdmissible (by omega) roomK sGrowing
  rw [mapS 2 roomW] at sCell
  have modes :
      (S 2=7 ∧ U 2=13 ∧ carry U (K-3)=0 ∧ carry S (K-2)=0 ∧ P 2=14) ∨
      (S 2=8 ∧ U 2=13 ∧ carry U (K-3)=1 ∧ carry S (K-2)=0 ∧ P 2=15) ∨
      (S 2=9 ∧ U 2=14 ∧ carry U (K-3)=0 ∧ P 2=16+carry S (K-2)) ∨
      (S 2=16 ∧ U 2=17 ∧ carry U (K-3)=1 ∧ carry S (K-2)=1 ∧ P 2=14) ∨
      (S 2=17 ∧ U 2=18 ∧ carry U (K-3)=0 ∧ carry S (K-2)=1 ∧ P 2=15) ∨
      (S 2=18 ∧ U 2=18 ∧ carry U (K-3)=1 ∧ carry S (K-2)=1 ∧ P 2=16) := by omega
  refine ⟨uLow2,?_,uReflected,sLow2,?_,pIn,?_,pOut,rIn,?_,rOut,qIn,
    pInner,rInner,modes,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · omega
  · intro lowMode
    rcases source with ⟨first,low⟩ | ⟨first,low⟩ <;> omega
  · intro seventeen
    rcases source with ⟨first,low⟩ | ⟨first,low⟩ <;> omega
  · intro eighteen
    rcases source with ⟨first,low⟩ | ⟨first,low⟩ <;> omega
  · have choices : P 2=14 ∨ P 2=15 ∨ P 2=16 ∨ P 2=17 := by omega
    rcases choices with fourteen | fifteen | sixteen | seventeen
    · exact Or.inl (by omega)
    · have retained := pFifteen fifteen
      exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · have retained := pSeventeen seventeen
      exact Or.inr (Or.inr (Or.inr (by omega)))

theorem same_fourteen_first_event
    (r s W L i : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : FourteenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i) :
    EntryHistoryData r ∧ FourteenEntrySecond s r ∧
    ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
    ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i ∧
    i=2 ∧
    FourteenEventStates (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
      (ActualColumns (r+1)) (ActualColumns (r+2)) Q := by
  have time : r=s+2 := entry.1.1
  have tAdmissible := history.2.1 s (by omega)
  have uAdmissible := history.2.1 (s+1) (by omega)
  have tMap := history.2.2.1 s (by omega)
  have uMap := history.2.2.1 (s+1) (by omega)
  have tGrowing : carry (ActualColumns s) (ActualWidth s)=1 :=
    entry.1.2.2.2.2.1
  have uFlat : carry (ActualColumns (s+1)) (ActualWidth (s+1))=0 :=
    entry.1.2.2.2.2.2.1
  have width : ActualWidth s+1=ActualWidth r :=
    entry.1.2.2.2.2.2.2.2.symm
  have uWidth : ActualWidth (s+1)=ActualWidth r := by
    have stepWidth := tMap.1
    rw [nextWidth,tGrowing] at stepWidth
    simp only [Nat.one_ne_zero,if_false] at stepWidth
    omega
  have mapT : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns s) (ActualWidth s) j=ActualColumns (s+1) j := by
    intro j room
    exact (tMap.2 j (by omega)).symm
  have mapU : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns (s+1)) (ActualWidth r) j=ActualColumns r j := by
    intro j room
    have sameTime : (s+1)+1=r := by omega
    have step := uMap.2 j (by simpa only [sameTime] using room)
    rw [sameTime,uWidth] at step
    exact step.symm
  rw [uWidth] at uAdmissible uFlat
  have uHead : ActualColumns (s+1) 0=5 := entry.1.2.2.1
  have uSecond : ActualColumns (s+1) 1=13 := entry.2.1
  have uReflected : carry (ActualColumns (s+1)) (ActualWidth r-2)=1 := by
    have supplied := entry.2.2.1
    rw [uWidth] at supplied
    have index : ActualWidth r-1-1=ActualWidth r-2 := by omega
    rwa [index] at supplied
  have source :
      (ActualColumns s 1=8 ∧ carry (ActualColumns s) 2=0) ∨
      (ActualColumns s 1=17 ∧ carry (ActualColumns s) 2=1) := by
    rcases entry.2.2.2 with eight | seventeen
    · exact Or.inl ⟨eight.1,eight.2.2⟩
    · exact Or.inr ⟨seventeen.1,seventeen.2.2⟩
  have atTwo := fourteen_first_event_two
    (ActualWidth s) (ActualWidth r) W L i
    (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
    (ActualColumns (r+1)) (ActualColumns (r+2)) Q B
    tAdmissible uAdmissible width tGrowing uFlat mapT mapU
    uHead uSecond uReflected source rows event
  have twoEvent : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2 := by
    simpa only [atTwo] using event
  exact ⟨history,entry,rows,event,atTwo,
    fourteen_event_states (ActualWidth s) (ActualWidth r) W L
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
      (ActualColumns (r+1)) (ActualColumns (r+2)) Q B
      tAdmissible uAdmissible width tGrowing uFlat mapT mapU
      uHead uSecond uReflected source rows twoEvent⟩

/-- The original count-bearing body is a literal prefix. The supplied first
interior witness is reused before considering either pre-entry route. -/
def CountOneFourteenData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  ∃ r count : Nat,
    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      ∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W))

private theorem refine_count_one_fourteen
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneEntryData t L W d e g) :
    CountOneFourteenData t L W d e g := by
  obtain ⟨r,count,whole,interior,history⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨rows,i,event⟩ := interior one
  refine ⟨i,event,?_⟩
  intro s entry
  have retained := same_fourteen_first_event r s W L i
    (columnSum g W) (columnSum e L) (history one).1 entry rows event
  exact retained.2.2.2.2

def SelectedFourteenBoundaryData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedEntryHistoryData t L W d e g ∧
  (columnSum g W 0=11 → CountOneFourteenData t L W d e g)

private theorem refine_selected_fourteen
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedEntryHistoryData t L W d e g) :
    SelectedFourteenBoundaryData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact refine_count_one_fourteen t L W d e g (held.2 outer)

theorem same_selected_fourteen_boundary
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1) :
    SelectedFourteenBoundaryData t L W d e g := by
  exact refine_selected_fourteen t L W d e g
    (same_selected_eleven_entry_history t L W d e g old canonical growing)

theorem first_hit_fourteen_boundary
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    ((IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
      (∀ (W : Nat) (e g : Nat → Nat),
        IncomingEntryProfiledRun t L 3 W d e g →
        Canonical (orbit 196 (t-3)) g W →
        carry (columnSum g W) W=1 → SelectedEntryHistoryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedFourteenBoundaryData t L W d e g) := by
  have held := first_hit_eleven_entry_history t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_selected_fourteen t L W d e g (held.2 W e g old incoming growing)

#print axioms same_fourteen_first_event
#print axioms same_selected_fourteen_boundary
#print axioms first_hit_fourteen_boundary

end Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
