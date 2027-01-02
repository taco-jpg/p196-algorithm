import P196.Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard

/-!
SOURCE_ONLY_UNCOMPILED.
A necessary carry relation for the SAME original ReturnRows and ReturnInteriorAt.
The full actual second-column guard, including its real next row, rules out
the two small Q3 outlets. No independent carry or additional selector is assumed.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry

open DecimalDigits FoldedDecimal NormalizationBridge
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenGuard

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem small_third_growth_lower
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (room : 3<W) (qTwo : Q 2=9) (qSmall : Q 3≤5) :
    4≤Q 3 := by
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,doubleLowGuard,nonlow,cells⟩ := rows
  have qBits := carry_bounded Q W qAd.2.2.1
  have qZero : carry Q 0=0 := rfl
  have qStepZero := (folded_carry_transition Q W 0 (by omega)
    qAd.2.2.2.1).1
  have qStepOne := (folded_carry_transition Q W 1 (by omega)
    qAd.2.2.2.1).1
  have qStepTwo := (folded_carry_transition Q W 2 (by omega)
    qAd.2.2.2.1).1
  have qLowOne : carry Q 1=1 := by omega
  have qLowTwo : carry Q 2=1 := by omega
  have qLowThree : carry Q 3=1 := by omega
  have qIndexOne : W-1-1=W-2 := by omega
  have qIndexTwo : W-1-2=W-3 := by omega
  have qIndexThree : W-1-3=W-4 := by omega
  have qNextBound := qBits (W-4) (by omega)
  have qReverseThree := (folded_carry_transition Q W 3 room
    qAd.2.2.2.1).2
  rw [qIndexThree] at qReverseThree
  have qHighThree : carry Q (W-3)=0 := by omega
  have qReverseTwo := (folded_carry_transition Q W 2 (by omega)
    qAd.2.2.2.1).2
  rw [qIndexTwo] at qReverseTwo
  have qHighTwo : carry Q (W-2)=0 := by omega
  have qReverseOne := (folded_carry_transition Q W 1 (by omega)
    qAd.2.2.2.1).2
  rw [qIndexOne] at qReverseOne
  have qHighOne : carry Q (W-1)=0 := by omega

  have outer := next_column_overflow_outer Q W qAd.1 qGrowing
  rw [mapQ 0 (by omega)] at outer
  have bHead : B 0=2 := by omega
  have delayOne := folded_delay_update Q W 0 (by omega) qAd.2.2.2.1
  change extended Q W (W-1)=(Q 0+carry Q (W-1))%10 at delayOne
  have delayedOne : extended Q W (W-1)=1 := by omega
  have emitOne := folded_emission_overflow Q W 1 (by omega) qGrowing
  rw [mapQ 1 (by omega)] at emitOne
  have bOne : B 1=1 := by omega
  have delayTwo := folded_delay_update Q W 1 (by omega) qAd.2.2.2.1
  rw [qIndexOne] at delayTwo
  have delayedTwo : extended Q W (W-2)=9 := by omega
  have emitTwo := folded_emission_overflow Q W 2 (by omega) qGrowing
  rw [mapQ 2 (by omega)] at emitTwo
  have bTwo : B 2=9 := by omega
  have delayThree := folded_delay_update Q W 2 (by omega) qAd.2.2.2.1
  rw [qIndexTwo] at delayThree
  have delayedThree : extended Q W (W-3)=9 := by omega
  have emitThree := folded_emission_overflow Q W 3 room qGrowing
  rw [mapQ 3 (by omega)] at emitThree
  have bThird : B 3=10+Q 3 := by omega

  have bZero : carry B 0=0 := rfl
  have bStepZero := (folded_carry_transition B L 0 (by omega)
    bAd.2.2.2.1).1
  have bStepOne := (folded_carry_transition B L 1 (by omega)
    bAd.2.2.2.1).1
  have bStepTwo := (folded_carry_transition B L 2 (by omega)
    bAd.2.2.2.1).1
  have bLowOne : carry B 1=0 := by omega
  have bLowTwo : carry B 2=0 := by omega
  have bLowThree : carry B 3=0 := by omega
  have bGuardIndex : L-1-2=L-3 := by omega
  have atGuard := doubleLowGuard 2 (by omega)
  rw [bGuardIndex] at atGuard
  have nextLower := (nine_second_guard_next_high L B bAd bFlat
    (by omega) bHead bOne bTwo atGuard).2.2
  have bIndexThree : L-1-3=L-4 := by omega
  have nextEmission := folded_emission_no_overflow B L 3 (by omega)
    bAd.2.2.2.1 bFlat
  rw [bIndexThree] at nextEmission
  have bNextBound := carry_bounded B L bAd.2.2.1 (L-4) (by omega)
  have nextThird :
      nextColumns B L 3=2*(Q 3)+carry B (L-4) := by omega
  omega

theorem same_fourteen_third_carry
    (K W L : Nat) (S P R Q B : Nat → Nat) (i : Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q i)
    (pSecond : P 2=14) (pCases : P 3=14 ∨ P 3=15) :
    i=2 ∧ P 3=14+carry P (W-4) ∧
      ((P 3=14 ∧ carry P (W-4)=0 ∧ R 3=9 ∧
          carry R (W-4)=1 ∧ Q 3=9) ∨
       (P 3=15 ∧ carry P (W-4)=1 ∧ R 3=12 ∧
          Q 3=4+carry R (W-4))) := by
  have originalRows := rows
  have iTwo : i=2 := by
    have lower := interior.1
    apply Classical.byContradiction
    intro different
    have later : 2<i := by omega
    have earlier := (interior.2.2.2.2.1 2 (by decide) later).1
    omega
  rw [iTwo] at interior
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,doubleLowGuard,nonlow,cells⟩ := rows
  obtain ⟨lower,inside,gap,even,eventPrefix,sourcePrefix,pLoTwo,pHiTwo,
    rLoTwo,rHiTwo,qLoTwo,pLower,pUpper,rLower,qUpper,pInner,rInner,
    rEquation,qEquation,qNotThree,qNotEight,fifteenGuard,seventeenGuard⟩ :=
    interior
  have room : 3<W := by omega
  have eventIndex : W-1-2=W-3 := by omega
  have nextIndex : W-1-3=W-4 := by omega
  rw [eventIndex] at pInner rInner rEquation qEquation
  have rTwo : R 2=9 := by omega
  have pHighThree : carry P (W-3)=1 := by omega
  have rHighThree : carry R (W-3)=1 := by omega
  have qTwo : Q 2=9 := by omega
  have pStepTwo := (folded_carry_transition P W 2 (by omega)
    pAd.2.2.2.1).1
  have rStepTwo := (folded_carry_transition R W 2 (by omega)
    rAd.2.2.2.1).1
  have pLowThree : carry P 3=1 := by omega
  have rLowThree : carry R 3=0 := by omega
  have pNextBound := carry_bounded P W pAd.2.2.1 (W-4) (by omega)
  have rNextBound := carry_bounded R W rAd.2.2.1 (W-4) (by omega)
  have rReverse := (folded_carry_transition R W 3 room
    rAd.2.2.2.1).2
  rw [nextIndex] at rReverse
  have rEmission := folded_emission_no_overflow P W 3 room
    pAd.2.2.2.1 pFlat
  rw [nextIndex,mapP 3 room] at rEmission
  have qEmission := folded_emission_no_overflow R W 3 room
    rAd.2.2.2.1 rFlat
  rw [nextIndex,mapR 3 room] at qEmission
  have rRange : 9≤R 3 ∧ R 3≤12 := by
    rcases pCases with h | h <;> omega
  have qRange : Q 3=9 ∨ Q 3≤5 := by
    by_cases atNine : R 3=9
    · left
      have rNextOne : carry R (W-4)=1 := by omega
      omega
    · right
      have rTen : 10≤R 3 := by omega
      omega
  have qLower : Q 3=9 ∨ 4≤Q 3 := by
    rcases qRange with nine | small
    · exact Or.inl nine
    · exact Or.inr (small_third_growth_lower K W L S P R Q B
        originalRows room qTwo small)
  have pRelation : P 3=14+carry P (W-4) := by
    rcases pCases with h | h <;> rcases qLower with hq | hq <;> omega
  refine ⟨iTwo,pRelation,?_⟩
  rcases pCases with pFourteen | pFifteen
  · left
    have pNextZero : carry P (W-4)=0 := by omega
    have rNine : R 3=9 := by omega
    have rNextOne : carry R (W-4)=1 := by omega
    have qNine : Q 3=9 := by omega
    exact ⟨pFourteen,pNextZero,rNine,rNextOne,qNine⟩
  · right
    have pNextOne : carry P (W-4)=1 := by omega
    have rTwelve : R 3=12 := by omega
    have qEquationThird : Q 3=4+carry R (W-4) := by omega
    exact ⟨pFifteen,pNextOne,rTwelve,qEquationThird⟩

end Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry
