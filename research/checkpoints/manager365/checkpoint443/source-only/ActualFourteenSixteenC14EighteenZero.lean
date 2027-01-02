import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenZero

/- SOURCE_ONLY_UNCOMPILED.
The complete supplied history, earlier fourth ports, and d9c forward ports
remain first. The previously selected A-fourth17 conditional is retained.
In the A-fourth18/xi0 arm the actual P fifth ordinary inlet is lambda1.
The F-fourth3 case is excluded through the old B/A fifth join and the
original A/T/S/R sixth cells; F-fourth4 remains. No new raw17 assumption,
selector, return, or whole C14 exclusion is introduced. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenZero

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

private theorem original_three_fifth_ten
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fThree : ActualColumns (u-13) 3=3)
    (fUpper : ActualColumns (u-13) 4≤13) :
    ActualColumns (u-13) 4=10 := by
  let H := ActualColumns (u-7)
  let Aold := ActualColumns (u-8)
  let Bold := ActualColumns (u-9)
  let Cold := ActualColumns (u-10)
  let Dold := ActualColumns (u-11)
  let Eold := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let V := ActualWidth (u-7)
  let Z := ActualWidth (u-9)
  let oldAlpha := carry H (V-1)
  let oldBeta := carry H (V-2)
  let oldGamma := carry H (V-3)
  let oldXi := carry Bold (Z-3)
  let oldEta := carry Bold (Z-4)
  change F 3=3 at fThree
  change F 4≤13 at fUpper
  change carry Bold (Z-1)=0 at epsilonZero

  have eleven : FourteenSixteenSecondElevenAt u :=
    held.1.1.1.1.1.1.1
  have oldAlphaOne := eleven.2 previous
  change oldAlpha=1 at oldAlphaOne
  have oldSource := eleven.1.2 previous
  dsimp only [GrowingSixteenIntoSevenAt] at oldSource
  obtain ⟨_oldRoom,oldWidths,bAd,bGrow,bMap,_bHead,_bOrdOne,
    _bSecond,_bOrdTwo,_bDelayOne,_bDelayTwo,_bThirdCell,_oldNotZero⟩ :=
    oldSource
  change Z+1=V at oldWidths
  change Admissible Z Bold at bAd
  change carry Bold Z=1 at bGrow
  change (∀ j, nextColumns Bold Z j=Aold j) at bMap

  have oldPrevious := previous
  dsimp only [GrowingFifteenPreviousAt] at oldPrevious
  obtain ⟨_hRoom,_hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,_hOrdTwo,
    _hThird,_hOrdThree,_hFourth,_hOrdFour,_hFifth,
    _aWidth,aAd,_aFlat,_aMap,_aHead,_aOrdOne,_aRefOne,
    _aSecond,_aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,
    _aOrdFour,aModes⟩ := oldPrevious
  change Admissible V Aold at aAd
  change ((oldAlpha=0 ∧ Aold 3=3+10*oldBeta+4*oldGamma ∧
      carry Aold (V-4)=oldGamma) ∨
    (oldAlpha=1 ∧ Aold 3=2+10*oldBeta+5*oldGamma ∧
      carry Aold (V-4)+oldGamma=1)) at aModes

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,_gAd,_gGrow,_gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,_fCell,
    oldBetaZero,_oldGammaZero⟩ := zeroData
  change 6≤Z at room
  change carry Bold (Z-2)=0 at zetaZero
  change Admissible Z Dold at dAd
  change carry Dold Z=0 at dFlat
  change (∀ j, nextColumns Dold Z j=Cold j) at dMap
  change Admissible Z Eold at eAd
  change carry Eold Z=0 at eFlat
  change (∀ j, nextColumns Eold Z j=Dold j) at eMap
  change Admissible Z F at fAd
  change carry F Z=0 at fFlat
  change (∀ j, nextColumns F Z j=Eold j) at fMap
  change (oldBeta=0 → oldGamma=1 ∧ Cold 3=12+4*oldXi ∧
    Dold 3=16+2*oldXi ∧ Eold 3=8+oldXi ∧
    ((oldXi=0 ∧ F 3=3 ∧ carry F 4=0 ∧ carry F (Z-4)=1) ∨
     (oldXi=1 ∧ (F 3=4 ∨ F 3=9) ∧ carry F (Z-4)=0))) at oldBetaZero
  have earlier := (same_original_earlier_fourth_ports u held secondOne
    previous epsilonZero).2
  dsimp only [EarlierFourthPortsAt] at earlier
  have oldModes : oldBeta=0 ∧ oldGamma=1 ∧ carry F (Z-4)=1 := by
    rcases earlier with low | middle | high <;> omega
  obtain ⟨_gammaOne,cFourth,dFourth,eFourth,fModes⟩ := oldBetaZero oldModes.1
  have oldXiZero : oldXi=0 := by
    rcases fModes with low | high <;> omega
  have fOrdinary : carry F 4=0 := by
    rcases fModes with low | high <;> omega
  have cTwelve : Cold 3=12 := by omega
  have dSixteen : Dold 3=16 := by omega
  have eEight : Eold 3=8 := by omega
  have aRefFourth : carry Aold (V-4)=0 := by
    rcases aModes with low | high <;> omega

  have eightData := held.1.1.1.1.1.1.2 secondOne previous
  dsimp only [EightPredecessorPortsAt] at eightData
  obtain ⟨_cWidth,cAd,cFlat,cMap,_cHead,_cOrdOne,_cRefOne,
    _cSecond,_cOrdTwo,_cRefTwo,_bThird,_bOrdThree,_bDelayThree,
    _cThird,_cOrdThree,_cRefThree,cCell,_cFifth,bModes,_zeroZero⟩ :=
    eightData
  change Admissible Z Cold at cAd
  change carry Cold Z=0 at cFlat
  change (∀ j, nextColumns Cold Z j=Bold j) at cMap
  have bFourth : Bold 3=4 ∧ carry Bold 4=0 ∧
      extended Bold Z (Z-4)=4+oldEta := by
    rcases bModes with first | second | third | fourth <;> omega
  obtain ⟨cEmission,cOrdinary,cReflected⟩ := cCell
  obtain ⟨dEmission,dOrdinary,dReflected⟩ := dCell
  obtain ⟨eEmission,eOrdinary,eReflected⟩ := eCell
  change Bold 3=(Cold 3+carry Bold (Z-1))%10+
    (Cold 3+carry Cold (Z-4))%10 at cEmission
  change carry Cold 4=(Cold 3+carry Bold (Z-1))/10 at cOrdinary
  change carry Cold (Z-3)=(Cold 3+carry Cold (Z-4))/10 at cReflected
  change Cold 3=Dold 3%10+(Dold 3+carry Dold (Z-4))%10 at dEmission
  change carry Dold 4=Dold 3/10 at dOrdinary
  change carry Dold (Z-3)=(Dold 3+carry Dold (Z-4))/10 at dReflected
  change Dold 3=Eold 3%10+(Eold 3+carry Eold (Z-4))%10 at eEmission
  change carry Eold 4=Eold 3/10 at eOrdinary
  change carry Eold (Z-3)=(Eold 3+carry Eold (Z-4))/10 at eReflected
  have cCut := carry_bounded Cold Z cAd.2.2.1 (Z-4) (by omega)
  have dCut := carry_bounded Dold Z dAd.2.2.1 (Z-4) (by omega)
  have eCut := carry_bounded Eold Z eAd.2.2.1 (Z-4) (by omega)
  have cPorts : carry Cold 4=1 ∧ carry Cold (Z-4)=0 := by omega
  have dPorts : carry Dold 4=1 ∧ carry Dold (Z-4)=0 := by omega
  have ePorts : carry Eold 4=0 ∧ carry Eold (Z-4)=0 := by omega

  /- The original old-A reflected fourth is supplied by oldAlpha=1 and
     oldGamma=1. Bold's next reflected cut remains oldEta; it is not set to0. -/
  have fFive := actual_flat_cell F Z 4 (Eold 4) fAd (by omega) fFlat (fMap 4)
  have eFive := actual_flat_cell Eold Z 4 (Dold 4) eAd (by omega) eFlat (eMap 4)
  have dFive := actual_flat_cell Dold Z 4 (Cold 4) dAd (by omega) dFlat (dMap 4)
  have cFive := actual_flat_cell Cold Z 4 (Bold 4) cAd (by omega) cFlat (cMap 4)
  have bFive := actual_grow_cell Bold Z 4 (Aold 4) bAd (by omega) bGrow (bMap 4)
  have aNext := carry_bounded Aold V aAd.2.2.1 (V-5) (by omega)
  have aReflected := (folded_carry_transition Aold V 4 (by omega)
    aAd.2.2.2.1).2
  rw [show V-1-4=V-5 by omega] at aReflected
  rcases fFive with ⟨_f4,_fL4,_fH4,_fL5,fH5,_fO4,fR4,fE4⟩
  rcases eFive with ⟨_e4,_eL4,_eH4,_eL5,eH5,_eO4,eR4,eE4⟩
  rcases dFive with ⟨_d4,_dL4,_dH4,_dL5,dH5,_dO4,dR4,dE4⟩
  rcases cFive with ⟨_c4,_cL4,_cH4,_cL5,cH5,_cO4,cR4,cE4⟩
  rcases bFive with ⟨_b4,_bL4,_bH4,_bL5,_bH5,_bO4,_bR4,_bD4,bE4⟩
  have fLower : 9≤F 4 := by omega
  by_cases ten : F 4=10
  · exact ten
  · have alternatives : F 4=9 ∨ F 4=11 ∨ F 4=12 ∨ F 4=13 := by omega
    rcases alternatives with nine | elevenCase | twelve | thirteen <;> omega

private theorem original_eighteen_xi_zero_three_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (fThree : ActualColumns (u-13) 3=3) : False := by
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
  change F 3=3 at fThree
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
    rcases sModes with first | second | third <;> omega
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
  have nine := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at nine
  obtain ⟨_pRoom,pWidth,pAd,pGrow,pMap,_pHead,_pSecond,_pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,
    _pDelayOne,_pDelayTwo,_pDelayThree,_gFourth,_pFourthOrdinary,
    _pRefFourth,pDelayFour,_fLower,_fUpper,gFourth,
    gOrdFour,gRefThree,_fgBound,pOrdFour,pRelation⟩ := nine
  change N+1=J at pWidth
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  change extended P N (N-4)=(P 3+carry P (N-4))%10 at pDelayFour
  change G 3=F 3 at gFourth
  change carry G 4=0 at gOrdFour
  change carry G (J-3)=0 at gRefThree
  change carry P 4=lambda at pOrdFour
  change P 3+1=F 3+9*lambda at pRelation
  have lambdaBound : lambda≤1 :=
    carry_bounded P N pAd.2.2.1 (N-3) (by omega)
  have rhoBound : rho≤1 :=
    carry_bounded R K rAd.2.2.1 (K-4) (by omega)
  have sigmaBound : sigma≤1 :=
    carry_bounded Q N qAd.2.2.1 (N-4) (by omega)
  have lambdaOneValue : lambda=1 := by omega
  have rhoOne : rho=1 := by omega
  have sigmaZero : sigma=0 := by omega
  have qFifteen : Q 3=15 := by omega
  have pEleven : P 3=11 := by omega
  have pOrdinary : carry P 4=1 := by omega
  have qTransition := (folded_carry_transition Q N 3 (by omega)
    qAd.2.2.2.1).1
  have qOrdinary : carry Q 4=1 := by omega

  have oldZero := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at oldZero
  obtain ⟨_oldRoom,_oldZeta,_dWidth,_dAd,_dFlat,_dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,_eAd,_eFlat,_eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    _fWidth,fAd,_fFlat,_fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,fRefThree,
    _gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,_dCell,_eCell,_fCell,
    _oldBetaZero,_oldGammaZero⟩ := oldZero
  change Admissible Z F at fAd
  change carry F (Z-3)=0 at fRefThree
  change J+1=Z at gWidth
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap

  have earlier := (same_original_earlier_fourth_ports u held secondOne
    previous epsilonZero).2
  dsimp only [EarlierFourthPortsAt] at earlier
  have fRefFourth : carry F (Z-4)=1 := by
    rcases earlier with low | middle | high <;> omega

  /- The P fifth ordinary inlet is lambda=1 in this arm. It is not
     the lambda0 inlet used in the earlier A-fourth17 proof. -/
  have aFive := actual_grow_cell A L 4 (T 4) aAd (by omega) aGrow (aMap 4)
  have tFive := actual_flat_cell T M 4 (S 4) tAd (by omega) tFlat (tMap 4)
  have sFive := actual_grow_cell S M 4 (R 4) sAd (by omega) sGrow (sMap 4)
  have rFive := actual_flat_cell R K 4 (Q 4) rAd (by omega) rFlat (rMap 4)
  have qFive := actual_flat_cell Q N 4 (P 4) qAd (by omega) qFlat (qMap 4)
  have pFive := actual_grow_cell P N 4 (G 4) pAd (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell G J 4 (F 4) gAd (by omega) gGrow (gMap 4)
  rcases aFive with ⟨_a4,_aL4,_aH4,_aL5,aH5,aO4,aR4,aD4,aE4⟩
  rcases tFive with ⟨_t4,_tL4,_tH4,_tL5,tH5,tO4,tR4,tE4⟩
  rcases sFive with ⟨_s4,_sL4,sH4,_sL5,sH5,sO4,sR4,sD4,sE4⟩
  rcases rFive with ⟨_r4,_rL4,_rH4,_rL5,rH5,_rO4,rR4,rE4⟩
  rcases qFive with ⟨_q4,_qL4,_qH4,_qL5,qH5,_qO4,qR4,qE4⟩
  rcases pFive with ⟨_p4,_pL4,pH4,_pL5,pH5,_pO4,pR4,_pD4,pE4⟩
  rcases gFive with ⟨_g4,_gL4,gH4,_gL5,gH5,_gO4,gR4,_gD4,gE4⟩
  have tFifthWindow : 8≤T 4 ∧ T 4≤9 := by omega
  have rFifthWindow : 13≤R 4 ∧ R 4≤15 := by omega
  have qFifthWindow : 6≤Q 4 ∧ Q 4≤9 := by omega
  have pFifthCases : P 4=9 ∨ (13≤P 4 ∧ P 4≤18) := by omega
  have pDelayFifth : extended P N (N-4)=1+carry P (N-4) := by omega
  have gDelayed := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayed
  have gDelayFifth : extended G J (J-4)=3+carry G (J-4) := by omega
  have gFifthWindow : 1≤G 4 ∧ G 4≤11 := by
    rcases pFifthCases with nine | high <;> omega
  have fFifthUpper : F 4≤13 := by omega
  have fTen := original_three_fifth_ten u held secondOne previous
    epsilonZero fThree fFifthUpper
  change F 4=10 at fTen
  have gSeven : G 4=7 := by omega
  have pFourteen : P 4=14 := by
    rcases pFifthCases with nine | high <;> omega
  have qSix : Q 4=6 ∧ carry Q (N-5)=1 := by omega
  have rThirteen : R 4=13 ∧ carry R (K-5)=0 := by omega
  have tEight : T 4=8 ∧ carry T (M-5)=0 ∧ S 4=17 := by omega
  have aFifth : A 4=9 ∧ kappa=0 ∧ carry A (L-5)=0 ∧
      carry A 5=1 ∧ extended A L (L-5)=9 := by omega
  have sixRoom : 6≤L := by
    by_cases narrow : L=5
    · have mirror := aAd.2.2.2.1 0 (by omega)
      have reflected : L-1-0=4 := by omega
      rw [reflected] at mirror
      omega
    · omega
  have tOrdinaryFive : carry T 5=0 := by omega
  have sOrdinaryFive : carry S 5=1 := by omega

  /- The sixth source cells use L, M, M, K respectively. The L=5
     coincidence was excluded using A0=14 and the derived A4=9. -/
  have aSix := actual_grow_cell A L 5 (T 5) aAd (by omega) aGrow (aMap 5)
  have tSix := actual_flat_cell T M 5 (S 5) tAd (by omega) tFlat (tMap 5)
  have sSix := actual_grow_cell S M 5 (R 5) sAd (by omega) sGrow (sMap 5)
  have rNext := carry_bounded R K rAd.2.2.1 (K-6) (by omega)
  have rReflected := (folded_carry_transition R K 5 (by omega)
    rAd.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at rReflected
  rcases aSix with ⟨_a5,_aL5',_aH5',_aL6,_aH6,_aO5,_aR5,_aD5,aE5⟩
  rcases tSix with ⟨_t5,_tL5',_tH5',_tL6,tH6,_tO5,tR5,tE5⟩
  rcases sSix with ⟨_s5,_sL5',_sH5',_sL6,sH6,_sO5,sR5,_sD5,sE5⟩
  have tSixthLower : 9≤T 5 := by omega
  have tSixth : T 5=9 ∧ carry T (M-6)=0 := by omega
  have sSixth : S 5=18 := by omega
  have sRefFifth : carry S (M-5)=1 := by omega
  have sDelaySixth : extended S M (M-5)=8 := by omega
  have rSixth : R 5=17 := by omega
  omega

theorem same_original_c14_high_forward_refined
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0) :
    FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=4) := by
  have old := same_original_c14_high_forward_cuts u held secondOne previous
    epsilonZero alphaFourteen zero
  refine ⟨old.1,old.2.1,old.2.2,?_,?_⟩
  · intro seventeen
    have selected := same_original_c14_seventeen_forward_zero u held secondOne
      previous epsilonZero alphaFourteen zero seventeen
    exact selected.2.2.2
  · intro eighteen xiZero
    have profile := old.2.2
    dsimp only [C14HighForwardCutsAt] at profile
    have modes := profile.2 eighteen
    have qPhysical := held.1.1.1.2 secondOne previous epsilonZero
    have qAd : Admissible (ActualWidth (u-15)) (ActualColumns (u-16)) :=
      qPhysical.2.2.1
    have sigmaBound := carry_bounded (ActualColumns (u-16))
      (ActualWidth (u-15)) qAd.2.2.1 (ActualWidth (u-15)-4) (by omega)
    rcases modes.2.2 with low | high
    · by_cases sigmaOne :
        carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1
      · exact ⟨sigmaOne,by omega⟩
      · have fThree : ActualColumns (u-13) 3=3 := by omega
        exact False.elim (original_eighteen_xi_zero_three_impossible u held
          secondOne previous epsilonZero alphaFourteen zero eighteen xiZero fThree)
    · omega

theorem same_original_c14_eighteen_zero_three_excluded
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (fThree : ActualColumns (u-13) 3=3) : False :=
  original_eighteen_xi_zero_three_impossible u held secondOne previous
    epsilonZero alphaFourteen zero eighteen xiZero fThree

end Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero
