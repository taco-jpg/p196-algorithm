import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEndpoint

/-!
SOURCE_ONLY_UNCOMPILED.
Necessary third-column profile of the SAME supplied ReturnRows/ReturnInteriorAt
with S 2 = 16 and P 2 = 14. Every carry belongs to those physical rows.
No occurrence, width, selector, third-column, or independent carry premise is
added. Transitive import/native qualification remains open.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnSixteenThirdProfile

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem reflected_flat_lower
    (p r beta rho : Nat)
    (betaBound : beta≤1) (rhoBound : rho≤1)
    (sourceCut : 1=(p+beta)/10)
    (emission : r=(p+1)%10+(p+beta)%10)
    (targetCut : 1=(r+rho)/10) :
    14≤p := by
  by_cases small : p≤13
  · have nine : 9≤p := by omega
    by_cases atNine : p=9
    · have betaOne : beta=1 := by omega
      have rZero : r=0 := by omega
      omega
    · have ten : 10≤p := by omega
      have rSmall : r≤8 := by omega
      omega
  · omega

private theorem growing_sixteen_third_cases
    (s p sigma h : Nat)
    (sBound : s≤18) (sigmaBound : sigma≤1) (hBound : h≤1)
    (sourceCut : h=(s+sigma)/10)
    (emission : p=(s+1)%10+6+h) (lower : 14≤p) :
    (s=7 ∧ p=14) ∨ (s=8 ∧ p=15) ∨
    (s=16 ∧ p=14) ∨ (s=17 ∧ p=15) ∨ (s=18 ∧ p=16) := by
  by_cases small : s≤8
  · have hZero : h=0 := by omega
    have relation : p=s+7 := by omega
    omega
  · by_cases atNine : s=9
    · have pSmall : p≤7 := by omega
      omega
    · have ten : 10≤s := by omega
      have hOne : h=1 := by omega
      have relation : p+2=s := by omega
      omega

theorem same_sixteen_fourteen_third_profile
    (K W L : Nat) (S P R Q B : Nat → Nat) (i : Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q i)
    (sSecond : S 2=16) (pSecond : P 2=14) :
    i=2 ∧ 14≤P 3 ∧
      ((S 3=7 ∧ P 3=14) ∨ (S 3=8 ∧ P 3=15) ∨
       (S 3=16 ∧ P 3=14) ∨ (S 3=17 ∧ P 3=15) ∨
       (S 3=18 ∧ P 3=16)) := by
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
  have roomS : 3<K := by omega
  have roomP : 3<W := by omega
  have sIndex : K-1-3=K-4 := by omega
  have sPreviousIndex : K-1-2=K-3 := by omega
  have pIndex : W-1-3=W-4 := by omega
  have eventIndex : W-1-2=W-3 := by omega
  rw [eventIndex] at pInner rInner rEquation qEquation

  -- Both reflected cuts are forced by the original event equations.
  have rNine : R 2=9 := by omega
  have pHighThree : carry P (W-3)=1 := by omega
  have rHighThree : carry R (W-3)=1 := by omega
  have pOrdinary := (folded_carry_transition P W 2 (by omega)
    pAd.2.2.2.1).1
  have pLowThree : carry P 3=1 := by omega
  have pReflected := (folded_carry_transition P W 3 roomP
    pAd.2.2.2.1).2
  have rReflected := (folded_carry_transition R W 3 roomP
    rAd.2.2.2.1).2
  rw [pIndex] at pReflected rReflected
  have pNextBound := carry_bounded P W pAd.2.2.1 (W-4) (by omega)
  have rNextBound := carry_bounded R W rAd.2.2.1 (W-4) (by omega)
  have rEmission := folded_emission_no_overflow P W 3 roomP
    pAd.2.2.2.1 pFlat
  rw [pIndex,mapP 3 roomP] at rEmission
  have pThirdLower : 14≤P 3 :=
    reflected_flat_lower (P 3) (R 3)
      (carry P (W-4)) (carry R (W-4)) pNextBound rNextBound
      (by simpa only [pHighThree] using pReflected)
      (by simpa only [pLowThree] using rEmission)
      (by simpa only [rHighThree] using rReflected)

  -- The same growing S row supplies its ordinary cut and delayed digit.
  have sOrdinary := (folded_carry_transition S K 2 (by omega)
    sAd.2.2.2.1).1
  have sLowTwoBound := carry_bounded S K sAd.2.2.1 2 (by omega)
  have sLowThree : carry S 3=1 := by omega
  have sReflected := (folded_carry_transition S K 3 roomS
    sAd.2.2.2.1).2
  rw [sIndex] at sReflected
  have sigmaBound := carry_bounded S K sAd.2.2.1 (K-4) (by omega)
  have highBound := carry_bounded S K sAd.2.2.1 (K-3) (by omega)
  have sThirdBound := sAd.2.2.1 3 roomS
  have sDelay := folded_delay_update S K 2 (by omega) sAd.2.2.2.1
  rw [sPreviousIndex] at sDelay
  have delayed : extended S K (K-3)=6+carry S (K-3) := by omega
  have pEmission := folded_emission_overflow S K 3 roomS sGrowing
  rw [mapS 3 roomP,sLowThree,delayed] at pEmission
  have growingEquation :
      P 3=(S 3+1)%10+6+carry S (K-3) := by
    simpa only [Nat.add_assoc] using pEmission
  exact ⟨iTwo,pThirdLower,
    growing_sixteen_third_cases (S 3) (P 3)
      (carry S (K-4)) (carry S (K-3)) sThirdBound sigmaBound highBound
      sReflected growingEquation pThirdLower⟩

end Direct196Nongrowth.ThreeEntryElevenReturnSixteenThirdProfile
