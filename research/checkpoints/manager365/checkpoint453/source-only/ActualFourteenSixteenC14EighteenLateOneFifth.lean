import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext

/- SOURCE_ONLY_UNCOMPILED.
The SAME original history excludes F-fourth6 by its genuine fifth maps.
The A18/xi1 F-fourth8 arm is kept distinct and uses the additive public
old-eight supplier from the selected d8c source. No A18-to-A8 cast,
new actual row, clock/width premise or original17 wrapper is introduced. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EighteenLateOneFifth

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
open Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext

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

theorem actual_old_six_fourth_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fSix : ActualColumns (u-13) 3=6) : False := by
  let H := ActualColumns (u-7)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let P := ActualColumns (u-15)
  let V := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  let beta := carry H (V-2)
  let gamma := carry H (V-3)
  let lambda := carry P (N-3)
  change F 3=6 at fSix
  have earlier := (same_original_earlier_fourth_ports u held secondOne
    previous epsilonZero).2
  dsimp only [EarlierFourthPortsAt] at earlier
  have oldCuts : beta=1 ∧ gamma=1 ∧ carry F (M-4)=1 := by
    rcases earlier with low | middle | high <;> omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,_zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,dOrdThree,dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,eOrdThree,eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,fRefThree,
    gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,fCell,_betaZero,_gammaZero⟩ := zeroData
  change 6≤M at room
  change Admissible M D at dAd
  change carry D M=0 at dFlat
  change (∀ j, nextColumns D M j=C j) at dMap
  change carry D 3=0 at dOrdThree
  change carry D (M-3)=1 at dRefThree
  change Admissible M E at eAd
  change carry E M=0 at eFlat
  change (∀ j, nextColumns E M j=D j) at eMap
  change carry E 3=0 at eOrdThree
  change carry E (M-3)=beta at eRefThree
  change Admissible M F at fAd
  change carry F M=0 at fFlat
  change (∀ j, nextColumns F M j=E j) at fMap
  change carry F (M-3)=0 at fRefThree
  change 5≤J at gRoom
  change J+1=M at gWidth
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap
  change C 3=D 3%10+(D 3+carry D (M-4))%10 ∧
    carry D 4=D 3/10 ∧
    carry D (M-3)=(D 3+carry D (M-4))/10 at dCell
  change D 3=E 3%10+(E 3+carry E (M-4))%10 ∧
    carry E 4=E 3/10 ∧
    carry E (M-3)=(E 3+carry E (M-4))/10 at eCell
  change E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 ∧
    carry F 4=(F 3+1)/10 ∧
    carry F (M-3)=(F 3+carry F (M-4))/10 at fCell
  have dRefFour := carry_bounded D M dAd.2.2.1 (M-4) (by omega)
  have eRefFour := carry_bounded E M eAd.2.2.1 (M-4) (by omega)
  have dFourthBound := dAd.2.2.1 3 (by omega)
  have eFourth : E 3=14 ∧ carry E 4=1 ∧ carry E (M-4)=1 := by omega
  have dFourth : D 3=9 ∧ carry D 4=0 ∧ carry D (M-4)=1 := by omega
  have fOrdFour : carry F 4=0 := by omega

  have pData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at pData
  obtain ⟨pRoom,pWidth,pAd,pGrow,pMap,pHead,_pSecond,_pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,
    _pDelayOne,_pDelayTwo,_pDelayThree,_gFourth,_pFourthOrdinary,
    _pRefFourth,pDelayFour,_fLower,_fUpper,gFourth,
    gOrdFour,_gRefThree,_fgBound,pOrdFour,pRelation⟩ := pData
  change 4≤N at pRoom
  change N+1=J at pWidth
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  change P 0=9 at pHead
  change extended P N (N-4)=(P 3+carry P (N-4))%10 at pDelayFour
  change G 3=F 3 at gFourth
  change carry G 4=0 at gOrdFour
  change carry P 4=lambda at pOrdFour
  change P 3+1=F 3+9*lambda at pRelation
  have lambdaBit : lambda≤1 :=
    carry_bounded P N pAd.2.2.1 (N-3) (by omega)
  have pFourthModes : (lambda=0 ∧ P 3=5) ∨ (lambda=1 ∧ P 3=14) := by omega
  have pWide : 5≤N := by
    by_cases four : N=4
    · have mirror := pAd.2.2.2.1 0 (by omega)
      rw [show N-1-0=3 by omega] at mirror
      rcases pFourthModes with low | high <;> omega
    · omega
  have gDelay := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelay
  have gRefFour := carry_bounded G J gAd.2.2.1 (J-4) (by omega)
  have actualGDelay : extended G J (J-4)=6+carry G (J-4) := by omega
  have pFive := actual_grow_cell P N 4 (G 4) pAd (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell G J 4 (F 4) gAd (by omega) gGrow (gMap 4)
  rcases pFive with ⟨pBound,pLo,pHi,pLoNext,pHiNext,pOrd,pRef,pDelayed,pOut⟩
  rcases gFive with ⟨gBound,gLo,gHi,gLoNext,gHiNext,gOrd,gRef,gDelayed,gOut⟩
  have gFifthUpper : G 4≤15 := by
    rcases pFourthModes with low | high <;> omega
  have fFifthUpper : F 4≤16 := by omega

  have fFive := actual_flat_cell F M 4 (E 4) fAd (by omega) fFlat (fMap 4)
  have eFive := actual_flat_cell E M 4 (D 4) eAd (by omega) eFlat (eMap 4)
  have dFive := actual_flat_cell D M 4 (C 4) dAd (by omega) dFlat (dMap 4)
  rcases fFive with ⟨fBound,fLo,fHi,fLoNext,fHiNext,fOrd,fRef,fOut⟩
  rcases eFive with ⟨eBound,eLo,eHi,eLoNext,eHiNext,eOrd,eRef,eOut⟩
  rcases dFive with ⟨dBound,dLo,dHi,dLoNext,dHiNext,dOrd,dRef,dOut⟩
  have eFifthUpper : E 4≤13 := by omega
  have dFifthUpper : D 4≤8 := by omega
  omega

/- The actual A18/xi1 branch first removes rho0/F6. For rho1/F8,
   the same exported old-eight record retains both gamma phases and all
   four fifth profiles. The gamma0 neutral case uses the original
   C→B→O cells; gamma1 uses the original S→R→Q→P→G cells.
   Every index5 domain follows from the retained actual width chain. -/

private theorem actual_eighteen_one_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiOne : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=1) :
    False := by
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
  let H := ActualColumns (u-7)
  let O := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let V := ActualWidth (u-7)
  let oldBeta := carry H (V-2)
  let oldGamma := carry H (V-3)
  let beta := carry S (M-2)
  let eta := carry S (M-3)
  let delta := carry A (L-2)
  let zeta := carry A (L-3)
  let kappa := carry A (L-4)
  let xi := carry T (M-4)
  let rho := carry R (K-4)
  let sigma := carry Q (N-4)
  let lambda := carry P (N-3)
  change carry B (Z-1)=0 at epsilonZero
  change beta=0 at zero
  change A 3=18 at eighteen
  change xi=1 at xiOne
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
  have sFourth : S 3=6 := by omega
  have sOrdinary : carry S 4=0 := by omega
  have rFourth : R 3=8 := by omega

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

  have original := same_original_c14_high_forward_refined u held secondOne
    previous epsilonZero alphaFourteen zero
  have high := original.2.2.1
  dsimp only [C14HighForwardCutsAt] at high
  have highEighteen := high.2 eighteen
  change lambda=1 ∧ R 3=7+xi ∧
    ((xi=0 ∧ rho=1 ∧ F 3=3+sigma) ∨
     (xi=1 ∧ sigma=1 ∧ F 3=6+2*rho ∧ oldBeta=1)) at highEighteen
  have selected : lambda=1 ∧ sigma=1 ∧ F 3=6+2*rho ∧ oldBeta=1 := by
    rcases highEighteen.2.2 with lowCase | highCase <;> omega
  have rhoBit : rho≤1 :=
    carry_bounded R K rAd.2.2.1 (K-4) (by omega)
  by_cases rhoZero : rho=0
  · have fSix : ActualColumns (u-13) 3=6 := by omega
    exact actual_old_six_fourth_impossible u held secondOne previous
      epsilonZero fSix
  have rhoOne : rho=1 := by omega
  have fEight : F 3=8 := by omega
  have qFourthValue : Q 3=17 := by omega
  have qCuts := folded_carry_transition Q N 3 (by omega) qAd.2.2.2.1
  have qOrdFour : carry Q 4=1 := by omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨oldRoom,zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,dOrdThree,dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,eOrdThree,eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,fRefThree,
    gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,fCell,_betaZero,_gammaZero⟩ := zeroData
  change 6≤Z at oldRoom
  change Admissible Z D at dAd
  change carry D Z=0 at dFlat
  change (∀ j, nextColumns D Z j=C j) at dMap
  change carry D 3=0 at dOrdThree
  change carry D (Z-3)=1 at dRefThree
  change Admissible Z E at eAd
  change carry E Z=0 at eFlat
  change (∀ j, nextColumns E Z j=D j) at eMap
  change carry E 3=0 at eOrdThree
  change carry E (Z-3)=oldBeta at eRefThree
  change Admissible Z F at fAd
  change carry F Z=0 at fFlat
  change (∀ j, nextColumns F Z j=E j) at fMap
  change carry F (Z-3)=0 at fRefThree
  change 5≤J at gRoom
  change J+1=Z at gWidth
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap
  change C 3=D 3%10+(D 3+carry D (Z-4))%10 ∧
    carry D 4=D 3/10 ∧
    carry D (Z-3)=(D 3+carry D (Z-4))/10 at dCell
  change D 3=E 3%10+(E 3+carry E (Z-4))%10 ∧
    carry E 4=E 3/10 ∧
    carry E (Z-3)=(E 3+carry E (Z-4))/10 at eCell
  change E 3=(F 3+1)%10+(F 3+carry F (Z-4))%10 ∧
    carry F 4=(F 3+1)/10 ∧
    carry F (Z-3)=(F 3+carry F (Z-4))/10 at fCell
  change carry B (Z-2)=0 at zetaZero

  have pData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at pData
  obtain ⟨pRoom,pWidth,pAd,pGrow,pMap,pHead,_pSecond,_pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,
    _pDelayOne,_pDelayTwo,_pDelayThree,_gFourth,_pFourthOrdinary,
    _pRefFourth,pDelayFour,_fLower,_fUpper,gFourth,
    gOrdFour,_gRefThree,_fgBound,pOrdFour,pRelation⟩ := pData
  change 4≤N at pRoom
  change N+1=J at pWidth
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  change P 0=9 at pHead
  change extended P N (N-4)=(P 3+carry P (N-4))%10 at pDelayFour
  change G 3=F 3 at gFourth
  change carry G 4=0 at gOrdFour
  change carry P 4=lambda at pOrdFour
  change P 3+1=F 3+9*lambda at pRelation

  have pFourth : P 3=16 ∧ carry P 4=1 := by omega
  have pRefFourBit := carry_bounded P N pAd.2.2.1 (N-4) (by omega)
  have pDelay : extended P N (N-4)=6+carry P (N-4) := by omega
  have gDelay := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelay
  have gRefFourBit := carry_bounded G J gAd.2.2.1 (J-4) (by omega)
  have gDelayFour : extended G J (J-4)=8+carry G (J-4) := by omega
  have pFive := actual_grow_cell P N 4 (G 4) pAd (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell G J 4 (F 4) gAd (by omega) gGrow (gMap 4)
  have pSix := actual_grow_cell P N 5 (G 5) pAd (by omega) pGrow (pMap 5)
  have gSix := actual_grow_cell G J 5 (F 5) gAd (by omega) gGrow (gMap 5)
  rcases pFive with ⟨p5Bound,p5Lo,p5Hi,p5LoNext,p5HiNext,
    p5Ord,p5Ref,p5Delay,p5Out⟩
  rcases gFive with ⟨g5Bound,g5Lo,g5Hi,g5LoNext,g5HiNext,
    g5Ord,g5Ref,g5Delay,g5Out⟩
  rcases pSix with ⟨p6Bound,p6Lo,p6Hi,p6LoNext,p6HiNext,
    p6Ord,p6Ref,p6Delay,p6Out⟩
  rcases gSix with ⟨g6Bound,g6Lo,g6Hi,g6LoNext,g6HiNext,
    g6Ord,g6Ref,g6Delay,g6Out⟩
  have gFifthBounds : 6≤G 4 ∧ G 4≤16 := by omega
  have fLower : 9≤F 4 := by omega

  /- The exported old-eight theorem has the actual F8, old-H1 and
     fifth lower bound supplied here. No A8 predicate is used. -/
  have profile := actual_old_eight_fifth_ports u held secondOne previous
    epsilonZero fEight selected.2.2.2 fLower
  change oldGamma≤1 ∧ F 4=11+5*oldGamma ∧ carry F 5=1 ∧
    carry E 5=oldGamma ∧ carry D 5=0 ∧
    ((oldGamma=0 ∧ carry F (Z-5)=0 ∧ E 4=2 ∧
       carry E (Z-5)=0 ∧ carry D (Z-5)=0 ∧ carry C (Z-5)=1) ∨
     (oldGamma=0 ∧ carry F (Z-5)=1 ∧ E 4=3 ∧
       carry E (Z-5)=0 ∧ carry D (Z-5)=1 ∧ carry C (Z-5)=0) ∨
     (oldGamma=1 ∧ carry F (Z-5)=0 ∧ E 4=12 ∧
       carry E (Z-5)=1 ∧ carry D (Z-5)=1 ∧ carry C (Z-5)=0) ∨
     (oldGamma=1 ∧ carry F (Z-5)=1 ∧ E 4=13 ∧
       carry E (Z-5)=0 ∧ carry D (Z-5)=1 ∧ carry C (Z-5)=1)) at profile
  obtain ⟨gammaBit,fFifth,fOrdFive,eOrdFive,dOrdFive,profiles⟩ := profile
  have fSix := actual_flat_cell F Z 5 (E 5) fAd (by omega) fFlat (fMap 5)
  have eSix := actual_flat_cell E Z 5 (D 5) eAd (by omega) eFlat (eMap 5)
  have dSix := actual_flat_cell D Z 5 (C 5) dAd (by omega) dFlat (dMap 5)
  rcases fSix with ⟨f6Bound,f6Lo,f6Hi,f6LoNext,f6HiNext,f6Ord,f6Ref,f6Out⟩
  rcases eSix with ⟨e6Bound,e6Lo,e6Hi,e6LoNext,e6HiNext,e6Ord,e6Ref,e6Out⟩
  rcases dSix with ⟨d6Bound,d6Lo,d6Hi,d6LoNext,d6HiNext,d6Ord,d6Ref,d6Out⟩

  by_cases gammaZero : oldGamma=0
  · have gFivePorts : G 4=12 ∧ carry G (J-4)=1 ∧ carry G 5=1 ∧
        extended G J (J-5)=2+carry G (J-5) := by omega
    have pFiveModes :
        (P 4=5 ∧ carry P (N-4)=0) ∨
        (P 4=14 ∧ carry P (N-4)=1) := by omega
    have pNextDelay : extended P N (N-5)≤6 := by
      rcases pFiveModes with lowCase | highCase <;> omega
    have gSixthUpper : G 5≤15 := by omega
    have fSixthWindow : 2≤F 5 ∧ F 5≤11 := by omega
    rcases profiles with lowZero | lowOne | highZero | highOne
    · have eSixthUpper : E 5≤4 := by omega
      omega
    · have sixValues :
          F 5=11 ∧ carry F (Z-6)=1 ∧
          E 5=4 ∧ carry E (Z-6)=1 ∧
          D 5=9 ∧ carry D (Z-6)=1 ∧ C 5=9 := by omega

      /- The remaining neutral-D9 branch is tested against the SAME
         C→B→O rows, where O is the original row at u-8. -/
      have eightData := held.1.1.1.1.1.1.2 secondOne previous
      dsimp only [EightPredecessorPortsAt] at eightData
      obtain ⟨_cWidth,cAd,cFlat,cMap,_cHead,_cOrdOne,_cRefOne,
        _cSecond,_cOrdTwo,_cRefTwo,_bThird,bOrdThree,_bDelayThree,
        _cThird,_cOrdThree,cRefThree,cCell,_cFifth,_bModes,_zeroZero⟩ :=
        eightData
      change Admissible Z C at cAd
      change carry C Z=0 at cFlat
      change (∀ j, nextColumns C Z j=B j) at cMap
      change carry B 3=carry B (Z-2) at bOrdThree
      change carry C (Z-3)+carry B (Z-2)=1 at cRefThree
      change B 3=(C 3+carry B (Z-1))%10+
          (C 3+carry C (Z-4))%10 ∧
        carry C 4=(C 3+carry B (Z-1))/10 ∧
        carry C (Z-3)=(C 3+carry C (Z-4))/10 at cCell
      have eleven : FourteenSixteenSecondElevenAt u :=
        held.1.1.1.1.1.1.1
      have growing := eleven.1.2 previous
      dsimp only [GrowingSixteenIntoSevenAt] at growing
      obtain ⟨_bRoom,bWidth,bAd,bGrow,bMap,_bHead,_bOrdOne,
        _bSecond,_bOrdTwo,_bDelayOne,_bDelayTwo,_bThirdCell,_notZero⟩ :=
        growing
      change Z+1=V at bWidth
      change Admissible Z B at bAd
      change carry B Z=1 at bGrow
      change (∀ j, nextColumns B Z j=O j) at bMap
      have oldAlphaOne := eleven.2 previous
      change carry H (V-1)=1 at oldAlphaOne
      have hHistory := previous
      dsimp only [GrowingFifteenPreviousAt] at hHistory
      obtain ⟨hRoom,_hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,
        _hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFourth,_hFifth,
        _oWidth,oAd,oFlat,oMap,_oHead,_oOrdOne,_oRefOne,_oSecond,
        _oOrdTwo,_oRefTwo,_oThird,_oOrdThree,_oRefThree,oOrdFourth,oModes⟩ :=
        hHistory
      change 7≤V at hRoom
      change Admissible V O at oAd
      change carry O V=0 at oFlat
      change (∀ j, nextColumns O V j=H j) at oMap
      change carry O 4=oldBeta at oOrdFourth
      have oRefFourth : carry O (V-4)=1 := by
        rcases oModes with lowCase | highCase <;> omega
      have fFive := actual_flat_cell F Z 4 (E 4) fAd (by omega) fFlat (fMap 4)
      have eFive := actual_flat_cell E Z 4 (D 4) eAd (by omega) eFlat (eMap 4)
      have dFive := actual_flat_cell D Z 4 (C 4) dAd (by omega) dFlat (dMap 4)
      have cFive := actual_flat_cell C Z 4 (B 4) cAd (by omega) cFlat (cMap 4)
      have cSix := actual_flat_cell C Z 5 (B 5) cAd (by omega) cFlat (cMap 5)
      have bFour := actual_grow_cell B Z 3 (O 3) bAd (by omega) bGrow (bMap 3)
      have bFive := actual_grow_cell B Z 4 (O 4) bAd (by omega) bGrow (bMap 4)
      have bSix := actual_grow_cell B Z 5 (O 5) bAd (by omega) bGrow (bMap 5)
      have oFive := actual_flat_cell O V 4 (H 4) oAd (by omega) oFlat (oMap 4)
      have oSix := actual_flat_cell O V 5 (H 5) oAd (by omega) oFlat (oMap 5)
      rcases fFive with ⟨f5Bound,f5Lo,f5Hi,f5LoNext,f5HiNext,f5Ord,f5Ref,f5Out⟩
      rcases eFive with ⟨e5Bound,e5Lo,e5Hi,e5LoNext,e5HiNext,e5Ord,e5Ref,e5Out⟩
      rcases dFive with ⟨d5Bound,d5Lo,d5Hi,d5LoNext,d5HiNext,d5Ord,d5Ref,d5Out⟩
      rcases cFive with ⟨c5Bound,c5Lo,c5Hi,c5LoNext,c5HiNext,c5Ord,c5Ref,c5Out⟩
      rcases cSix with ⟨c6Bound,c6Lo,c6Hi,c6LoNext,c6HiNext,c6Ord,c6Ref,c6Out⟩
      rcases bFour with ⟨b4Bound,b4Lo,b4Hi,b4LoNext,b4HiNext,
        b4Ord,b4Ref,b4Delay,b4Out⟩
      rcases bFive with ⟨b5Bound,b5Lo,b5Hi,b5LoNext,b5HiNext,
        b5Ord,b5Ref,b5Delay,b5Out⟩
      rcases bSix with ⟨b6Bound,b6Lo,b6Hi,b6LoNext,b6HiNext,
        b6Ord,b6Ref,b6Delay,b6Out⟩
      rcases oFive with ⟨o5Bound,o5Lo,o5Hi,o5LoNext,o5HiNext,o5Ord,o5Ref,o5Out⟩
      rcases oSix with ⟨o6Bound,o6Lo,o6Hi,o6LoNext,o6HiNext,o6Ord,o6Ref,o6Out⟩
      have earlierFourth : E 3=18 ∧ carry E 4=1 ∧
          D 3=16 ∧ carry D 4=1 ∧ C 3=12 := by omega
      have cFourthOrdinary : carry C 4=1 := by omega
      have earlierFifth : D 4=7 ∧ C 4=16 ∧ carry C 5=1 ∧
          carry C (Z-4)=1 ∧ B 4=13 := by omega
      have bFourth : B 3=5 ∧ carry B 4=0 ∧
          extended B Z (Z-4)=5+carry B (Z-4) := by omega
      have bFifth : carry B (Z-4)=1 ∧ carry B 5=1 ∧
          O 4=9 ∧ carry O (V-5)=1 := by omega
      have cSixth : carry C (Z-6)=0 ∧ B 5=9 := by omega
      have oSixthUpper : O 5≤4 := by omega
      omega
    · omega
    · omega

  · have gammaOne : oldGamma=1 := by omega
    have gFivePorts : G 4=8 ∧ carry G (J-4)=0 ∧ carry G 5=0 := by omega
    have pFiveModes :
        (P 4=1 ∧ carry P (N-4)=0) ∨
        (P 4=10 ∧ carry P (N-4)=1) := by omega
    have sFive := actual_grow_cell S M 4 (R 4) sAd (by omega) sGrow (sMap 4)
    have sSix := actual_grow_cell S M 5 (R 5) sAd (by omega) sGrow (sMap 5)
    have rFive := actual_flat_cell R K 4 (Q 4) rAd (by omega) rFlat (rMap 4)
    have rSix := actual_flat_cell R K 5 (Q 5) rAd (by omega) rFlat (rMap 5)
    have qFive := actual_flat_cell Q N 4 (P 4) qAd (by omega) qFlat (qMap 4)
    have qSix := actual_flat_cell Q N 5 (P 5) qAd (by omega) qFlat (qMap 5)
    rcases sFive with ⟨s5Bound,s5Lo,s5Hi,s5LoNext,s5HiNext,
      s5Ord,s5Ref,s5Delay,s5Out⟩
    rcases sSix with ⟨s6Bound,s6Lo,s6Hi,s6LoNext,s6HiNext,
      s6Ord,s6Ref,s6Delay,s6Out⟩
    rcases rFive with ⟨r5Bound,r5Lo,r5Hi,r5LoNext,r5HiNext,r5Ord,r5Ref,r5Out⟩
    rcases rSix with ⟨r6Bound,r6Lo,r6Hi,r6LoNext,r6HiNext,r6Ord,r6Ref,r6Out⟩
    rcases qFive with ⟨q5Bound,q5Lo,q5Hi,q5LoNext,q5HiNext,q5Ord,q5Ref,q5Out⟩
    rcases qSix with ⟨q6Bound,q6Lo,q6Hi,q6LoNext,q6HiNext,q6Ord,q6Ref,q6Out⟩
    have sDelayBound : extended S M (M-4)≤7 := by omega
    have rFifthUpper : R 4≤16 := by omega
    have fixedFifth : R 4=15 ∧ carry R 5=1 ∧ carry R (K-5)=0 ∧
        Q 4=10 ∧ carry Q 5=1 ∧ carry Q (N-5)=0 ∧
        P 4=1 ∧ carry P 5=0 ∧ carry P (N-4)=0 := by
      rcases pFiveModes with lowCase | highCase <;> omega
    have sFifthModes :
        (S 4=9 ∧ carry S (M-4)=0 ∧ carry S (M-5)=0) ∨
        (S 4=18 ∧ carry S (M-4)=1) := by omega
    have sNextDelayLower : 8≤extended S M (M-5) := by
      rcases sFifthModes with neutralCase | highCase <;> omega
    have rSixthLower : 8≤R 5 := by omega
    have rNeutral : R 5=9 ∧ carry R (K-6)=0 ∧ Q 5=9 := by omega
    have qNeutral : carry Q (N-6)=0 ∧ P 5=9 := by omega
    have pNextDelay : extended P N (N-5)=1+carry P (N-5) := by omega
    have gSixthModes : G 5=10 ∨ G 5=11 := by omega
    have gNextReflected : carry G (J-5)=1 := by
      rcases gSixthModes with tenCase | elevenCase <;> omega
    have fSixthModes : F 5=9 ∨ F 5=10 := by
      rcases gSixthModes with tenCase | elevenCase <;> omega
    rcases profiles with lowZero | lowOne | highZero | highOne
    · omega
    · omega
    · have fNeutral : F 5=9 ∧ carry F (Z-6)=0 ∧ E 5=9 := by
        rcases fSixthModes with nineCase | tenCase <;> omega
      have dZero : D 5=0 := by omega
      omega
    · have eSixthUpper : E 5≤2 := by
        rcases fSixthModes with nineCase | tenCase <;> omega
      have dSixthUpper : D 5≤6 := by omega
      omega

theorem same_supplied_c14_eighteen_one_excluded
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
    (xiOne : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=1) :
    (FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
    (C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c ∧
      C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
        (columnSum v (ActualWidth ((u-17)-3)))
        (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) ∧
    (∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j) ∧
    False := by
  have original := same_original_c14_high_forward_refined u held secondOne
    previous epsilonZero alphaFourteen zero
  have aRoom : 3<ActualWidth ((u-17)-3) := by
    have width := rows.width
    have room := rows.room
    omega
  have canonicalFourth : columnSum v (ActualWidth ((u-17)-3)) 3=18 := by
    rw [columns 3 aRoom]
    exact eighteen
  have canonical := same_c14_fourth_fifth ((u-17)-3)
    (ActualWidth ((u-17)-3)) Jc v w c rows
    (Or.inr (Or.inr canonicalFourth))
  exact ⟨original,canonical,columns,
    actual_eighteen_one_impossible u held secondOne previous epsilonZero
      alphaFourteen zero eighteen xiOne⟩

end Direct196Nongrowth.ActualFourteenSixteenC14EighteenLateOneFifth
