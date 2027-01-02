import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded
import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut

/- SOURCE_ONLY_UNCOMPILED.
The SAME A18/xi0 supplied rows force actual A-fifth9.
The canonical C-fifth9 alias is excluded by the actual c74 predecessor maps;
C-fifth0 remains with C-fourth4/13 and both neutral sixth aliases.
The whole selected3e77 result and original C14 rows/fifth record remain first.
No original17 wrapper, new clock/width premise, or xi1 exclusion is added.
The c74 import selects the additive public predecessor export; every earlier
c74 declaration is unchanged. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EighteenCanonicalFifth

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

private theorem canonical_eighteen_fifth_lower
    (s K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows s K J v w c)
    (fifth : C14FourthFifthAt K J (columnSum v K)
      (columnSum w K) (columnSum c J))
    (eighteen : columnSum v K 3=18) :
    6≤columnSum v K 4 := by
  let A := columnSum v K
  let W := columnSum w K
  let C := columnSum c J
  have width := rows.width
  have room := fifth.sourceRoom
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have cBit := carry_bounded C J cAd.2.2.1 (J-4) (by omega)
  have wBit := carry_bounded W K wAd.2.2.1 (K-5) (by omega)
  have sourceCell := fifth.sourceFifth
  have middleCell := fifth.middleFifth
  have modes := fifth.fourthModes
  change A 3=18 at eighteen
  change C14FourthModes K J A W C at modes
  change carry C 5=(C 4+carry C 4)/10 ∧
    carry C (J-4)=(C 4+carry C (J-5))/10 ∧
    extended C J (J-5)=(C 4+carry C (J-5))%10 ∧
    W 4=(C 4+carry C 4)%10+extended C J (J-4) at sourceCell
  change carry W 5=W 4/10 ∧
    carry W (K-4)=(W 4+carry W (K-5))/10 ∧
    A 4=W 4%10+(W 4+carry W (K-5))%10 at middleCell
  change 6≤A 4
  rcases modes with mode | mode | mode | mode | mode <;> omega

private theorem original_eighteen_zero_fifth_nine
    (u Jc : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=0)
    (fifth : C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) :
    ActualColumns ((u-17)-3) 4=9 := by
  let r := u-17
  let A := ActualColumns (r-3)
  let T := ActualColumns (r-2)
  let S := ActualColumns (r-1)
  let L := ActualWidth (r-3)
  let M := ActualWidth (r-1)
  let beta := carry S (M-2)
  let delta := carry A (L-2)
  let zeta := carry A (L-3)
  let kappa := carry A (L-4)
  let xi := carry T (M-4)
  change beta=0 at zero
  change A 3=18 at eighteen
  change xi=0 at xiZero
  have full := held.2 secondOne previous epsilonZero
  have inner := full.2 alphaFourteen
  have ports := inner.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at ports
  rw [show r-1-1=r-2 by omega,show r-1-2=r-3 by omega] at ports
  obtain ⟨_mRoom,_tWidth,aRoom,aWidth,tAd,tFlat,tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,aAd,aGrow,aMap,aHead,_aOrdOne,
    _epsilonBound,deltaBound,zetaBound,kappaBound,_xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_aThird,_aOrdThree,
    aDelayThree,_tFourth,tOrdFour,_tRefFour,aFourth,aOrdFour,
    aRefFour,aDelayFour⟩ := ports
  change 4≤L at aRoom
  change L+1=M at aWidth
  change Admissible L A at aAd
  change carry A L=1 at aGrow
  change (∀ j, nextColumns A L j=T j) at aMap
  change A 0=14 at aHead
  change Admissible M T at tAd
  change carry T M=0 at tFlat
  change (∀ j, nextColumns T M j=S j) at tMap
  change delta≤1 at deltaBound
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change extended A L (L-3)+delta=3+5*beta+zeta at aDelayThree
  change T 3=(A 3+delta)%10+extended A L (L-3) at aFourth
  change carry A 4=(A 3+delta)/10 at aOrdFour
  change zeta=(A 3+kappa)/10 at aRefFour
  change extended A L (L-4)=(A 3+kappa)%10 at aDelayFour
  change carry T 4=(T 3+1)/10 at tOrdFour
  have aWide : 5≤L := by
    by_cases narrow : L=4
    · have mirror := aAd.2.2.2.1 0 (by omega)
      have reflected : L-1-0=3 := by omega
      rw [reflected] at mirror
      omega
    · omega
  have aOrdinary : carry A 4=1 := by omega
  have aDelay : extended A L (L-4)=8+kappa := by omega
  have tFourth : T 3=12 := by omega
  have tOrdinary : carry T 4=1 := by omega


  have sourceWidth := rows.width
  change Jc+1=L at sourceWidth
  have sourceRoom := fifth.sourceRoom
  have canonicalEighteen : columnSum v L 3=18 := by
    rw [columns 3 (by omega)]
    exact eighteen
  have lower := canonical_eighteen_fifth_lower (r-3) L Jc
    v w c rows fifth canonicalEighteen
  have matching := columns 4 (by omega)
  change columnSum v L 4=A 4 at matching
  have aFive := actual_grow_cell A L 4 (T 4) aAd (by omega) aGrow (aMap 4)
  have tFive := actual_flat_cell T M 4 (S 4) tAd (by omega) tFlat (tMap 4)
  rcases aFive with ⟨aBound,aLowBound,aRefBound,aNextLowBound,
    aNextRefBound,aOrd,aRef,aDelayed,aOut⟩
  rcases tFive with ⟨tBound,tLowBound,tRefBound,tNextLowBound,
    tNextRefBound,tOrd,tRef,tOut⟩
  change A 4=9
  omega

private theorem actual_source_thirteen_nine_eighteen_impossible
    (t K : Nat) (c : Nat → Nat)
    (canonical : Canonical (orbit 196 t) c K) (room : 7≤K)
    (head : columnSum c K 0=16) (second : columnSum c K 1=10)
    (third : columnSum c K 2=14)
    (fourth : columnSum c K 3=13)
    (fifth : columnSum c K 4=9)
    (sixth : columnSum c K 5=18) : False := by
  obtain ⟨d,e,f,g,h,L,_time,_sourceRoom,_width,_cCanonical,
    dCanonical,eCanonical,fCanonical,_gCanonical,_hCanonical,
    dMap,eMap,fMap,_gMap,_hMap,dFlat,eFlat,fFlat,_gFlat,_hGrow,
    _dPrefix,_ePrefix,_fPrefix,_gPrefix,_hPrefix,dCuts,eCuts,fCuts,
    _gCuts,_hInitialCuts,_hThirdCut,_hThirdDelay⟩ :=
      actual_sixteen_ten_fourteen_predecessors t K c canonical room head second third
  let C := columnSum c K
  let D := columnSum d K
  let E := columnSum e K
  let F := columnSum f K
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ dCanonical
  have eAd : Admissible K E :=
    NormalizationBridge.canonical_admissible _ _ _ eCanonical
  have fAd : Admissible K F :=
    NormalizationBridge.canonical_admissible _ _ _ fCanonical
  change carry D 3=0 ∧ carry D (K-3)=0 at dCuts
  change carry E 3=1 ∧ carry E (K-3)=1 at eCuts
  change carry F 3=0 ∧ carry F (K-3)=1 at fCuts
  change C 3=13 at fourth
  change C 4=9 at fifth
  change C 5=18 at sixth
  have dFourth := actual_flat_cell D K 3 (C 3) dAd
    (by omega) dFlat (dMap.columns 3 (by omega))
  rcases dFourth with ⟨dFourthBound,dFourthLo,dFourthHi,
    dFourthLoNext,dFourthHiNext,dFourthOrd,
    dFourthRef,dFourthOut⟩
  have dFifth := actual_flat_cell D K 4 (C 4) dAd
    (by omega) dFlat (dMap.columns 4 (by omega))
  rcases dFifth with ⟨dFifthBound,dFifthLo,dFifthHi,
    dFifthLoNext,dFifthHiNext,dFifthOrd,
    dFifthRef,dFifthOut⟩
  have dSixth := actual_flat_cell D K 5 (C 5) dAd
    (by omega) dFlat (dMap.columns 5 (by omega))
  rcases dSixth with ⟨dSixthBound,dSixthLo,dSixthHi,
    dSixthLoNext,dSixthHiNext,dSixthOrd,
    dSixthRef,dSixthOut⟩
  have eFourth := actual_flat_cell E K 3 (D 3) eAd
    (by omega) eFlat (eMap.columns 3 (by omega))
  rcases eFourth with ⟨eFourthBound,eFourthLo,eFourthHi,
    eFourthLoNext,eFourthHiNext,eFourthOrd,
    eFourthRef,eFourthOut⟩
  have eFifth := actual_flat_cell E K 4 (D 4) eAd
    (by omega) eFlat (eMap.columns 4 (by omega))
  rcases eFifth with ⟨eFifthBound,eFifthLo,eFifthHi,
    eFifthLoNext,eFifthHiNext,eFifthOrd,
    eFifthRef,eFifthOut⟩
  have eSixth := actual_flat_cell E K 5 (D 5) eAd
    (by omega) eFlat (eMap.columns 5 (by omega))
  rcases eSixth with ⟨eSixthBound,eSixthLo,eSixthHi,
    eSixthLoNext,eSixthHiNext,eSixthOrd,
    eSixthRef,eSixthOut⟩
  have fFourth := actual_flat_cell F K 3 (E 3) fAd
    (by omega) fFlat (fMap.columns 3 (by omega))
  rcases fFourth with ⟨fFourthBound,fFourthLo,fFourthHi,
    fFourthLoNext,fFourthHiNext,fFourthOrd,
    fFourthRef,fFourthOut⟩
  have fFifth := actual_flat_cell F K 4 (E 4) fAd
    (by omega) fFlat (fMap.columns 4 (by omega))
  rcases fFifth with ⟨fFifthBound,fFifthLo,fFifthHi,
    fFifthLoNext,fFifthHiNext,fFifthOrd,
    fFifthRef,fFifthOut⟩
  have fSixth := actual_flat_cell F K 5 (E 5) fAd
    (by omega) fFlat (fMap.columns 5 (by omega))
  rcases fSixth with ⟨fSixthBound,fSixthLo,fSixthHi,
    fSixthLoNext,fSixthHiNext,fSixthOrd,
    fSixthRef,fSixthOut⟩
  have dFour : D 3=6 ∧ carry D 4=0 ∧ carry D (K-4)=1 := by omega
  have eFour : E 3=12 ∧ carry E 4=1 ∧ carry E (K-4)=1 := by omega
  have fFour : F 3=16 ∧ carry F 4=1 ∧ carry F (K-4)=0 := by omega
  have dFiveModes : D 4=9 ∨ D 4=14 := by omega
  rcases dFiveModes with nine | fourteen
  · have dNext : carry D 5=0 ∧ carry D (K-5)=1 := by omega
    omega
  · have dNext : carry D 5=1 ∧ carry D (K-5)=1 := by omega
    have dSix : D 5=18 := by omega
    have eFive : E 4=16 ∧ carry E 5=1 ∧ carry E (K-5)=1 := by omega
    have eSix : E 5=18 := by omega
    have fFive : F 4=7 ∧ carry F 5=0 ∧ carry F (K-5)=1 := by omega
    omega

def C14EighteenZeroCanonicalFifthAt
    (u Jc : Nat) (v w c : Nat → Nat) : Prop :=
  let K := ActualWidth ((u-17)-3)
  let A := ActualColumns ((u-17)-3)
  let W := columnSum w K
  let C := columnSum c Jc
  A 4=9 ∧ columnSum v K 4=9 ∧
  W 4=4 ∧ carry W 5=0 ∧ carry W (K-5)=1 ∧
  (C 3=4 ∨ C 3=13) ∧
  C 4=0 ∧ carry C 5=0 ∧ carry C (Jc-4)=0 ∧
  extended C Jc (Jc-5)=carry C (Jc-5) ∧
  ((C 5=9 ∧ carry C 6=0 ∧ carry C (Jc-5)=0 ∧
      carry C (Jc-6)=0 ∧ W 5=9 ∧ carry W 6=0 ∧
      carry W (K-6)=1 ∧ A 5=9) ∨
   (C 5=9 ∧ carry C 6=0 ∧ carry C (Jc-5)=1 ∧
      carry C (Jc-6)=1 ∧ W 5=10 ∧ carry W 6=1 ∧
      A 5=carry W (K-6)) ∨
   (C 5=18 ∧ carry C 6=1 ∧ carry C (Jc-5)=1 ∧
      W 5=9 ∧ carry W 6=0 ∧ carry W (K-6)=1 ∧ A 5=9))

private theorem actual_eighteen_zero_canonical_fifth
    (u Jc : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=0)
    (fifth : C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) :
    C14EighteenZeroCanonicalFifthAt u Jc v w c := by
  let s := (u-17)-3
  let K := ActualWidth s
  let A := ActualColumns s
  let V := columnSum v K
  let W := columnSum w K
  let C := columnSum c Jc
  have width := rows.width
  have room := fifth.sourceRoom
  change Jc+1=K at width
  have aAd : Admissible K V :=
    NormalizationBridge.canonical_admissible _ _ _ rows.aCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have cAd : Admissible Jc C :=
    NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have actualNine := original_eighteen_zero_fifth_nine u Jc v w c held
    secondOne previous epsilonZero alphaFourteen rows columns zero eighteen xiZero fifth
  change A 4=9 at actualNine
  have canonicalNine : V 4=9 := by
    rw [columns 4 (by omega)]
    exact actualNine
  have canonicalEighteen : V 3=18 := by
    rw [columns 3 (by omega)]
    exact eighteen
  have modes := fifth.fourthModes
  change C14FourthModes K Jc V W C at modes
  have chosen :
      W 3=9 ∧ carry W (K-4)=0 ∧
      ((C 3=4 ∧ carry C 4=0 ∧ carry C (Jc-3)=0 ∧
        extended C Jc (Jc-4)=4+carry C (Jc-4)) ∨
       (C 3=13 ∧ carry C 4=1 ∧ carry C (Jc-3)=1 ∧
        extended C Jc (Jc-4)=3+carry C (Jc-4))) := by
    rcases modes with mode | mode | mode | mode | mode <;> omega
  have sourceCell := fifth.sourceFifth
  have middleCell := fifth.middleFifth
  change carry C 5=(C 4+carry C 4)/10 ∧
    carry C (Jc-4)=(C 4+carry C (Jc-5))/10 ∧
    extended C Jc (Jc-5)=(C 4+carry C (Jc-5))%10 ∧
    W 4=(C 4+carry C 4)%10+extended C Jc (Jc-4) at sourceCell
  change carry W 5=W 4/10 ∧
    carry W (K-4)=(W 4+carry W (K-5))/10 ∧
    V 4=W 4%10+(W 4+carry W (K-5))%10 at middleCell
  have cFiveBound := cAd.2.2.1 4 (by omega)
  have cRefFourBound := carry_bounded C Jc cAd.2.2.1 (Jc-4) (by omega)
  have cRefFiveBound := carry_bounded C Jc cAd.2.2.1 (Jc-5) (by omega)
  have wRefFiveBound := carry_bounded W K wAd.2.2.1 (K-5) (by omega)
  have wFive : W 4=4 ∧ carry W 5=0 ∧ carry W (K-5)=1 := by omega
  have cFiveModes : C 4=0 ∨
      (C 3=13 ∧ C 4=9 ∧ carry C 5=1 ∧ carry C (Jc-4)=1 ∧
        carry C (Jc-5)=1 ∧ extended C Jc (Jc-5)=0) := by
    rcases chosen.2.2 with low | high <;> omega
  have cSixth := actual_grow_cell C Jc 5 (W 5) cAd
    (by omega) rows.cGrow (rows.cMap.columns 5 (by omega))
  have wSixth := actual_flat_cell W K 5 (V 5) wAd
    (by omega) rows.wFlat (rows.wMap.columns 5 (by omega))
  rcases cSixth with ⟨cSixthBound,cSixthLo,cSixthHi,
    cSixthLoNext,cSixthHiNext,cSixthOrd,cSixthRef,cSixthDelay,cSixthOut⟩
  rcases wSixth with ⟨wSixthBound,wSixthLo,wSixthHi,
    wSixthLoNext,wSixthHiNext,wSixthOrd,wSixthRef,wSixthOut⟩
  have cZero : C 4=0 := by
    rcases cFiveModes with small | neutralCase
    · exact small
    · have cEighteen : C 5=18 := by omega
      exact False.elim (actual_source_thirteen_nine_eighteen_impossible
        (s-2) Jc c rows.cCanonical room rows.cHead rows.cSecond rows.cThird
        neutralCase.1 neutralCase.2.1 cEighteen)
  have cFive : carry C 5=0 ∧ carry C (Jc-4)=0 ∧
      extended C Jc (Jc-5)=carry C (Jc-5) := by
    rcases chosen.2.2 with low | high <;> omega
  have cFourth : C 3=4 ∨ C 3=13 := by
    rcases chosen.2.2 with low | high <;> omega
  have matchingSix := columns 5 (by omega)
  change V 5=A 5 at matchingSix
  have sixthModes :
      (C 5=9 ∧ carry C 6=0 ∧ carry C (Jc-5)=0 ∧
        carry C (Jc-6)=0 ∧ W 5=9 ∧ carry W 6=0 ∧
        carry W (K-6)=1 ∧ A 5=9) ∨
      (C 5=9 ∧ carry C 6=0 ∧ carry C (Jc-5)=1 ∧
        carry C (Jc-6)=1 ∧ W 5=10 ∧ carry W 6=1 ∧
        A 5=carry W (K-6)) ∨
      (C 5=18 ∧ carry C 6=1 ∧ carry C (Jc-5)=1 ∧
        W 5=9 ∧ carry W 6=0 ∧ carry W (K-6)=1 ∧ A 5=9) := by
    omega
  change A 4=9 ∧ V 4=9 ∧ W 4=4 ∧ carry W 5=0 ∧ carry W (K-5)=1 ∧
    (C 3=4 ∨ C 3=13) ∧ C 4=0 ∧ carry C 5=0 ∧ carry C (Jc-4)=0 ∧
    extended C Jc (Jc-5)=carry C (Jc-5) ∧ _
  exact ⟨actualNine,canonicalNine,wFive.1,wFive.2.1,wFive.2.2,
    cFourth,cZero,cFive.1,cFive.2.1,cFive.2.2,sixthModes⟩

theorem same_supplied_c14_eighteen_zero_canonical_fifth
    (u Jc : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=0) :
    (((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=4)) ∧
    C14EighteenZeroOlderAt u) ∧
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-5)=1) ∧
    (C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c ∧
      C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
        (columnSum v (ActualWidth ((u-17)-3)))
        (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) ∧
    C14EighteenZeroCanonicalFifthAt u Jc v w c := by
  have original := same_original_c14_eighteen_next_cut_one u held secondOne
    previous epsilonZero alphaFourteen zero eighteen xiZero
  have canonicalEighteen :
      columnSum v (ActualWidth ((u-17)-3)) 3=18 := by
    have width := rows.width
    have room := rows.room
    rw [columns 3 (by omega)]
    exact eighteen
  have fifth := same_c14_fourth_fifth ((u-17)-3) (ActualWidth ((u-17)-3))
    Jc v w c rows (Or.inr (Or.inr canonicalEighteen))
  have restriction := actual_eighteen_zero_canonical_fifth u Jc v w c held
    secondOne previous epsilonZero alphaFourteen rows columns zero eighteen xiZero fifth.2
  exact ⟨original,fifth,restriction⟩

private theorem original_eighteen_zero_small_sixth_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=0)
    (forward : C14HighForwardCutsAt u)
    (fFour : ActualColumns (u-13) 3=4)
    (wide : 6≤ActualWidth ((u-17)-3))
    (aNine : ActualColumns ((u-17)-3) 4=9)
    (sixSmall : ActualColumns ((u-17)-3) 5≤1 ∨
      ActualColumns ((u-17)-3) 5=9) : False := by
  let r := u-17
  let A := ActualColumns (r-3)
  let T := ActualColumns (r-2)
  let S := ActualColumns (r-1)
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let L := ActualWidth (r-3)
  let M := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  let Z := ActualWidth (u-9)
  let beta := carry S (M-2)
  let eta := carry S (M-3)
  let delta := carry A (L-2)
  let zeta := carry A (L-3)
  let kappa := carry A (L-4)
  let xi := carry T (M-4)
  let rho := carry R (K-4)
  let sigma := carry Q (N-4)
  let lambda := carry P (N-3)
  change beta=0 at zero
  change A 3=18 at eighteen
  change xi=0 at xiZero
  change F 3=4 at fFour
  change Q 1=14 at alphaFourteen
  have full := held.2 secondOne previous epsilonZero
  have inner := full.2 alphaFourteen
  have outer := full.1.1
  have ports := inner.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at ports
  rw [show r-1-1=r-2 by omega,show r-1-2=r-3 by omega] at ports
  obtain ⟨_mRoom,_tWidth,aRoom,aWidth,tAd,tFlat,tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,aAd,aGrow,aMap,aHead,_aOrdOne,
    _epsilonBound,deltaBound,zetaBound,kappaBound,_xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_aThird,_aOrdThree,
    aDelayThree,_tFourth,tOrdFour,_tRefFour,aFourth,aOrdFour,
    aRefFour,aDelayFour⟩ := ports
  change 4≤L at aRoom
  change L+1=M at aWidth
  change Admissible L A at aAd
  change carry A L=1 at aGrow
  change (∀ j, nextColumns A L j=T j) at aMap
  change A 0=14 at aHead
  change Admissible M T at tAd
  change carry T M=0 at tFlat
  change (∀ j, nextColumns T M j=S j) at tMap
  change delta≤1 at deltaBound
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change extended A L (L-3)+delta=3+5*beta+zeta at aDelayThree
  change T 3=(A 3+delta)%10+extended A L (L-3) at aFourth
  change carry A 4=(A 3+delta)/10 at aOrdFour
  change zeta=(A 3+kappa)/10 at aRefFour
  change extended A L (L-4)=(A 3+kappa)%10 at aDelayFour
  change carry T 4=(T 3+1)/10 at tOrdFour
  have aWide : 5≤L := by
    by_cases narrow : L=4
    · have mirror := aAd.2.2.2.1 0 (by omega)
      have reflected : L-1-0=3 := by omega
      rw [reflected] at mirror
      omega
    · omega
  have aOrdinary : carry A 4=1 := by omega
  have aDelay : extended A L (L-4)=8+kappa := by omega
  have tFourth : T 3=12 := by omega
  have tOrdinary : carry T 4=1 := by omega

  have growing := inner.1.1
  dsimp only [TwoSevenSevenGrowingAt] at growing
  obtain ⟨_rRoom,_sRoom,sWidth,sAd,sGrow,sMap,_sHead,_sOrdOne,
    _alphaBound,_betaBound,_etaBound,_sSecond,_sOrdTwo,_sOrdThree,
    sOrdFour,_sDelayOne,_sDelayTwo,_sRefFourth,sDelayFour,sModes⟩ := growing
  change M+1=K at sWidth
  change Admissible M S at sAd
  change carry S M=1 at sGrow
  change (∀ j, nextColumns S M j=R j) at sMap
  change carry S 4=eta at sOrdFour
  change extended S M (M-4)=(S 3+carry S (M-4))%10 at sDelayFour
  have sRelation : S 3+2=R 3+9*eta := by
    rcases sModes with firstCase | secondCase | thirdCase <;> omega
  have boundary := inner.2.2.1
  dsimp only [GrowingFourteenFourthAt] at boundary
  obtain ⟨sameEta,_tOrdinary,balance,_range,_high⟩ := boundary
  change eta=beta at sameEta
  change S 3+19=2*T 3+xi+20*beta at balance
  have sFourth : S 3=5 := by omega
  have sOrdinary : carry S 4=0 := by omega
  have rFourth : R 3=7 := by omega

  dsimp only [EightZeroFourHistoryPortsAt] at outer
  obtain ⟨rAd,rMap,_qRanges,rCases⟩ := outer
  change Admissible K R at rAd
  change (∀ j, nextColumns R K j=Q j) at rMap
  have rPhysical : carry R K=0 ∧ K=N ∧ carry R 4=0 ∧
      Q 3=2*R 3+rho ∧
      4*R 3+2*rho+sigma=F 3+18+9*lambda ∧
      (lambda=1 → 7≤R 3) := by
    rcases rCases with flat | grown
    · rcases flat with ⟨rFlat,rWidth,_rHead,_rOrdOne,_rRefOne,choices⟩
      rcases choices with nineCase | fourteenCase
      · have wrong := nineCase.1
        change Q 1=9 at wrong
        omega
      · rcases fourteenCase with ⟨_qSecond,_rSecond,_rThird,_rOrdTwo,
          _rOrdThree,_rRefTwo,_rRefThree,_rLower,_rUpper,rOrdFour,
          qFourth,joint,_lambdaZero,lambdaOne,_growing⟩
        exact ⟨rFlat,rWidth,rOrdFour,qFourth,joint,lambdaOne⟩
    · rcases grown with ⟨_rGrow,_rWidth,_rRoom,qNine,_rest⟩
      change Q 1=9 at qNine
      omega
  obtain ⟨rFlat,rWidth,rOrdinary,qFourth,joint,lambdaOne⟩ := rPhysical
  have flatFour := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at flatFour
  obtain ⟨_nRoom,_qWidth,qAd,qFlat,qMap,_qHead,_qOrdOne,
    _qRefOne,_qRefTwo,qOrdThree,_qFourth,_qModes⟩ := flatFour
  change Admissible N Q at qAd
  change carry Q N=0 at qFlat
  change (∀ j, nextColumns Q N j=P j) at qMap
  change carry Q 3=1 at qOrdThree

  change 6≤L at wide
  change A 4=9 at aNine
  change A 5≤1 ∨ A 5=9 at sixSmall
  have high := forward
  dsimp only [C14HighForwardCutsAt] at high
  have highEighteen := high.2 eighteen
  change lambda=1 ∧ R 3=7+xi ∧
    ((xi=0 ∧ rho=1 ∧ F 3=3+sigma) ∨
     (xi=1 ∧ sigma=1 ∧ F 3=6+2*rho ∧
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) at highEighteen
  have rhoOne : rho=1 := by
    rcases highEighteen.2.2 with low | high <;> omega
  have sigmaOne : sigma=1 := by
    rcases highEighteen.2.2 with low | high <;> omega
  have aFifth := actual_grow_cell A L 4 (T 4) aAd
    (by omega) aGrow (aMap 4)
  rcases aFifth with ⟨aFifthBound,aFifthLo,aFifthHi,
    aFifthLoNext,aFifthHiNext,aFifthOrd,aFifthRef,aFifthDelayed,
    aFifthOut⟩
  have aSixth := actual_grow_cell A L 5 (T 5) aAd
    (by omega) aGrow (aMap 5)
  rcases aSixth with ⟨aSixthBound,aSixthLo,aSixthHi,
    aSixthLoNext,aSixthHiNext,aSixthOrd,aSixthRef,aSixthDelayed,
    aSixthOut⟩
  have tFifth := actual_flat_cell T M 4 (S 4) tAd
    (by omega) tFlat (tMap 4)
  rcases tFifth with ⟨tFifthBound,tFifthLo,tFifthHi,
    tFifthLoNext,tFifthHiNext,tFifthOrd,tFifthRef,
    tFifthOut⟩
  have tSixth := actual_flat_cell T M 5 (S 5) tAd
    (by omega) tFlat (tMap 5)
  rcases tSixth with ⟨tSixthBound,tSixthLo,tSixthHi,
    tSixthLoNext,tSixthHiNext,tSixthOrd,tSixthRef,
    tSixthOut⟩
  have sFifth := actual_grow_cell S M 4 (R 4) sAd
    (by omega) sGrow (sMap 4)
  rcases sFifth with ⟨sFifthBound,sFifthLo,sFifthHi,
    sFifthLoNext,sFifthHiNext,sFifthOrd,sFifthRef,sFifthDelayed,
    sFifthOut⟩
  have sSixth := actual_grow_cell S M 5 (R 5) sAd
    (by omega) sGrow (sMap 5)
  rcases sSixth with ⟨sSixthBound,sSixthLo,sSixthHi,
    sSixthLoNext,sSixthHiNext,sSixthOrd,sSixthRef,sSixthDelayed,
    sSixthOut⟩
  have rFifth := actual_flat_cell R K 4 (Q 4) rAd
    (by omega) rFlat (rMap 4)
  rcases rFifth with ⟨rFifthBound,rFifthLo,rFifthHi,
    rFifthLoNext,rFifthHiNext,rFifthOrd,rFifthRef,
    rFifthOut⟩
  have rSixth := actual_flat_cell R K 5 (Q 5) rAd
    (by omega) rFlat (rMap 5)
  rcases rSixth with ⟨rSixthBound,rSixthLo,rSixthHi,
    rSixthLoNext,rSixthHiNext,rSixthOrd,rSixthRef,
    rSixthOut⟩
  have qFifth := actual_flat_cell Q N 4 (P 4) qAd
    (by omega) qFlat (qMap 4)
  rcases qFifth with ⟨qFifthBound,qFifthLo,qFifthHi,
    qFifthLoNext,qFifthHiNext,qFifthOrd,qFifthRef,
    qFifthOut⟩
  have qSixth := actual_flat_cell Q N 5 (P 5) qAd
    (by omega) qFlat (qMap 5)
  rcases qSixth with ⟨qSixthBound,qSixthLo,qSixthHi,
    qSixthLoNext,qSixthHiNext,qSixthOrd,qSixthRef,
    qSixthOut⟩
  have aNextOrdinary : carry A 5=1 := by omega
  have aNextReflected : carry A (L-5)=kappa := by omega
  have tFifthValue : T 4=8+kappa := by omega
  have kappaModes : kappa=0 ∨ kappa=1 := by omega
  rcases kappaModes with kappaZero | kappaOne
  · have tFive : T 4=8 ∧ carry T 5=0 := by omega
    have sFive : S 4=17+carry T (M-5) ∧ carry S (M-4)=1 := by omega
    have rFive : R 4=14 ∧ carry R (K-5)=1 ∧ Q 4=9 := by omega
    have qNextReflected : carry Q (N-5)=1 := by omega
    have tNextReflected : carry T (M-5)=1 := by omega
    have sFiveExact : S 4=18 ∧ carry S 5=1 ∧
        extended S M (M-5)=8+carry S (M-5) := by omega
    have aNextDelay : extended A L (L-5)=9 := by omega
    have sSixthModes : S 5≤3 ∨ S 5=9 := by
      rcases sixSmall with small | nine <;> omega
    have rSixthUpper : R 5≤12 := by
      rcases sSixthModes with small | nine <;> omega
    have qSixthUpper : Q 5≤6 := by omega
    omega
  · have aSixthValue : A 5=9 := by
      rcases sixSmall with small | nine <;> omega
    have aNextDelay : extended A L (L-5)=0 := by omega
    have tFive : T 4=9 ∧ carry T 5=1 ∧ carry T (M-5)=0 := by omega
    have tSix : T 5=0 ∧ carry T (M-6)=0 := by omega
    have sSix : S 5=1 ∧ carry S (M-5)=0 := by omega
    have sFive : S 4=9 ∧ carry S (M-4)=0 ∧ carry S 5=0 ∧
        extended S M (M-5)=9 := by omega
    have rFive : R 4=14 ∧ carry R (K-5)=1 ∧ Q 4=9 := by omega
    have qNextReflected : carry Q (N-5)=1 := by omega
    have rSix : R 5=10 := by omega
    have qSixthUpper : Q 5≤2 := by omega
    omega

theorem same_supplied_c14_eighteen_zero_excluded
    (u Jc : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=0) :
    ((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=4)) ∧
    C14EighteenZeroOlderAt u) ∧
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-5)=1) ∧
    (C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c ∧
      C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
        (columnSum v (ActualWidth ((u-17)-3)))
        (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) ∧
    C14EighteenZeroCanonicalFifthAt u Jc v w c) ∧ False := by
  have full := same_supplied_c14_eighteen_zero_canonical_fifth
    u Jc v w c held secondOne previous epsilonZero alphaFourteen
    rows columns zero eighteen xiZero
  refine ⟨full,?_⟩
  have original := full.1
  have forward : C14HighForwardCutsAt u := original.1.1.2.2.1
  have older := original.1.2
  dsimp only [C14EighteenZeroOlderAt] at older
  have fFour : ActualColumns (u-13) 3=4 := older.2.2.1
  have width := rows.width
  have room := full.2.1.2.sourceRoom
  have wide : 6≤ActualWidth ((u-17)-3) := by omega
  have window := full.2.2
  dsimp only [C14EighteenZeroCanonicalFifthAt] at window
  have aNine : ActualColumns ((u-17)-3) 4=9 := window.1
  have sixthModes := window.2.2.2.2.2.2.2.2.2.2
  have sixSmall : ActualColumns ((u-17)-3) 5≤1 ∨
      ActualColumns ((u-17)-3) 5=9 := by
    have wAd := NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
    have bit := carry_bounded (columnSum w (ActualWidth ((u-17)-3)))
      (ActualWidth ((u-17)-3)) wAd.2.2.1
      (ActualWidth ((u-17)-3)-6) (by omega)
    rcases sixthModes with low | neutralCase | high <;> omega
  exact original_eighteen_zero_small_sixth_impossible u held secondOne previous
    epsilonZero alphaFourteen zero eighteen xiZero forward fFour wide aNine sixSmall

end Direct196Nongrowth.ActualFourteenSixteenC14EighteenCanonicalFifth
