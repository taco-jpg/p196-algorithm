import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero

/- SOURCE_ONLY_UNCOMPILED.
The selected98a supplied record and both prior A17/A18 conditionals remain
first. In the A18/xi0 arm the true lambda1 fifth cells exclude old-H0.
The surviving old-H1 record retains the distinct old-B cuts at Z-4 and Z-5.
The next-cut0 implication is conditional; neither next-cut mode is excluded.
No raw17 caller, new selector, return, or whole C14 exclusion is introduced. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne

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
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero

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

private theorem original_eighteen_zero_four_fifth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (fFour : ActualColumns (u-13) 3=4) :
    7≤ActualColumns (u-13) 4 ∧ ActualColumns (u-13) 4≤9 := by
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
  have sigmaOne : sigma=1 := by omega
  have qFifteen : Q 3=15 := by omega
  have pTwelve : P 3=12 := by omega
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
  have fRefFourth : carry F (Z-4)=0 := by
    rcases earlier with low | middle | high <;> omega

  have aFive := actual_grow_cell A L 4 (T 4) aAd (by omega) aGrow (aMap 4)
  have tFive := actual_flat_cell T M 4 (S 4) tAd (by omega) tFlat (tMap 4)
  have sFive := actual_grow_cell S M 4 (R 4) sAd (by omega) sGrow (sMap 4)
  have rFive := actual_flat_cell R K 4 (Q 4) rAd (by omega) rFlat (rMap 4)
  have qFive := actual_flat_cell Q N 4 (P 4) qAd (by omega) qFlat (qMap 4)
  have pFive := actual_grow_cell P N 4 (G 4) pAd (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell G J 4 (F 4) gAd (by omega) gGrow (gMap 4)
  rcases aFive with ⟨_a4,_aL4,_aH4,_aL5,_aH5,_aO4,_aR4,_aD4,aE4⟩
  rcases tFive with ⟨_t4,_tL4,_tH4,_tL5,tH5,_tO4,tR4,tE4⟩
  rcases sFive with ⟨_s4,_sL4,sH4,_sL5,sH5,_sO4,sR4,_sD4,sE4⟩
  rcases rFive with ⟨_r4,_rL4,_rH4,_rL5,rH5,_rO4,rR4,rE4⟩
  rcases qFive with ⟨_q4,_qL4,_qH4,_qL5,qH5,_qO4,qR4,qE4⟩
  rcases pFive with ⟨_p4,_pL4,pH4,_pL5,pH5,_pO4,pR4,_pD4,pE4⟩
  rcases gFive with ⟨_g4,_gL4,gH4,_gL5,gH5,_gO4,gR4,_gD4,gE4⟩
  have tFifthWindow : 8≤T 4 ∧ T 4≤9 := by omega
  have rFifthWindow : 13≤R 4 ∧ R 4≤15 := by omega
  have qFifthWindow : 9≤Q 4 ∧ Q 4≤11 := by omega
  have pFifthWindow : P 4≤4 := by omega
  have pRefFourth : carry P (N-4)=0 := by omega
  have pDelayFifth : extended P N (N-4)=2 := by omega
  have gFifthWindow : 3≤G 4 ∧ G 4≤7 := by omega
  have gRefFourth : carry G (J-4)=0 := by omega
  have gDelayed := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayed
  have gDelayFifth : extended G J (J-4)=4 := by omega
  have fNext := carry_bounded F Z fAd.2.2.1 (Z-5) (by omega)
  have fReflected := (folded_carry_transition F Z 4 (by omega)
    fAd.2.2.2.1).2
  rw [show Z-1-4=Z-5 by omega] at fReflected
  change 7≤F 4 ∧ F 4≤9
  omega

private theorem original_four_fifth_old_zero_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (fWindow : 7≤ActualColumns (u-13) 4 ∧ ActualColumns (u-13) 4≤9)
    (oldZero : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=0) :
    False := by
  let H := ActualColumns (u-7)
  let B := ActualColumns (u-9)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let V := ActualWidth (u-7)
  let Z := ActualWidth (u-9)
  let oldBeta := carry H (V-2)
  change F 3=4 at fFour
  change 7≤F 4 ∧ F 4≤9 at fWindow
  change oldBeta=0 at oldZero
  have data := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at data
  obtain ⟨room,_zeta,_dWidth,_dAd,_dFlat,_dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,eAd,_eFlat,_eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,_gAd,_gGrow,_gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,_dCell,_eCell,fCell,
    betaZero,_gammaZero⟩ := data
  change 6≤Z at room
  change Admissible Z E at eAd
  change carry E (Z-3)=oldBeta at eRefThree
  change Admissible Z F at fAd
  change carry F Z=0 at fFlat
  change (∀ j, nextColumns F Z j=E j) at fMap
  have low := betaZero oldZero
  obtain ⟨_gamma,_c,_d,eFourth,modes⟩ := low
  have oldXi : carry B (Z-3)=1 := by
    rcases modes with first | second <;> omega
  have fRefFourth : carry F (Z-4)=0 := by
    rcases modes with first | second <;> omega
  have eNine : E 3=9 := by omega
  have fOrdinary : carry F 4=0 := by
    obtain ⟨_fEmission,fOrd,_fReflected⟩ := fCell
    omega
  have eCut := carry_bounded E Z eAd.2.2.1 (Z-4) (by omega)
  have eThird := (folded_carry_transition E Z 3 (by omega)
    eAd.2.2.2.1).2
  rw [show Z-1-3=Z-4 by omega] at eThird
  have eRefFourth : carry E (Z-4)=0 := by omega
  have fFive := actual_flat_cell F Z 4 (E 4) fAd (by omega) fFlat (fMap 4)
  rcases fFive with ⟨_f4,_fL4,_fH4,_fL5,fH5,_fO4,fR4,fE4⟩
  have eLower : 14≤E 4 := by omega
  have eNext := carry_bounded E Z eAd.2.2.1 (Z-5) (by omega)
  have eFourth := (folded_carry_transition E Z 4 (by omega)
    eAd.2.2.2.1).2
  rw [show Z-1-4=Z-5 by omega] at eFourth
  omega

def C14EighteenZeroOlderAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let Aold := ActualColumns (u-8)
  let Bold := ActualColumns (u-9)
  let Cold := ActualColumns (u-10)
  let Dold := ActualColumns (u-11)
  let Eold := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let V := ActualWidth (u-7)
  let Z := ActualWidth (u-9)
  carry H (V-2)=1 ∧ carry H (V-3)=1 ∧
  F 3=4 ∧ 7≤F 4 ∧ F 4≤9 ∧ carry F (Z-4)=0 ∧
  Bold 3=9 ∧ carry Bold 4=0 ∧ carry Bold (Z-4)=1 ∧
  extended Bold Z (Z-4)=0 ∧
  (carry Bold (Z-5)=0 →
    F 4=9 ∧ Eold 4=18 ∧ Dold 4=17 ∧ Cold 4=15 ∧
    carry F (Z-5)=0 ∧ carry Eold (Z-5)=1 ∧ carry Dold (Z-5)=1 ∧
    Bold 4=10+carry Cold (Z-5) ∧ Aold 4=carry Cold (Z-5))

private theorem original_four_fifth_older_ports
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (fWindow : 7≤ActualColumns (u-13) 4 ∧ ActualColumns (u-13) 4≤9) :
    C14EighteenZeroOlderAt u := by
  let H := ActualColumns (u-7)
  let Aold := ActualColumns (u-8)
  let Bold := ActualColumns (u-9)
  let Cold := ActualColumns (u-10)
  let Dold := ActualColumns (u-11)
  let Eold := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let V := ActualWidth (u-7)
  let Z := ActualWidth (u-9)
  let oldBeta := carry H (V-2)
  let oldGamma := carry H (V-3)
  change F 3=4 at fFour
  change 7≤F 4 ∧ F 4≤9 at fWindow
  change carry Bold (Z-1)=0 at epsilonZero
  have hAd : Admissible V H := previous.2.1
  have betaBound := carry_bounded H V hAd.2.2.1 (V-2) (by omega)
  have betaOne : oldBeta=1 := by
    by_cases low : oldBeta=0
    · exact False.elim (original_four_fifth_old_zero_impossible u held
        secondOne previous epsilonZero fFour fWindow low)
    · omega
  have earlier := (same_original_earlier_fourth_ports u held secondOne
    previous epsilonZero).2
  dsimp only [EarlierFourthPortsAt] at earlier
  have gammaOne : oldGamma=1 := by
    rcases earlier with low | middle | high <;> omega
  have fRefFourth : carry F (Z-4)=0 := by
    rcases earlier with low | middle | high <;> omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,_gAd,_gGrow,_gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,fCell,
    _oldBetaZero,_oldGammaZero⟩ := zeroData
  change 6≤Z at room
  change carry Bold (Z-2)=0 at zetaZero
  change Admissible Z Dold at dAd
  change carry Dold Z=0 at dFlat
  change (∀ j, nextColumns Dold Z j=Cold j) at dMap
  change carry Dold (Z-3)=1 at dRefThree
  change Admissible Z Eold at eAd
  change carry Eold Z=0 at eFlat
  change (∀ j, nextColumns Eold Z j=Dold j) at eMap
  change carry Eold (Z-3)=oldBeta at eRefThree
  change Admissible Z F at fAd
  change carry F Z=0 at fFlat
  change (∀ j, nextColumns F Z j=Eold j) at fMap
  have eightData := held.1.1.1.1.1.1.2 secondOne previous
  dsimp only [EightPredecessorPortsAt] at eightData
  obtain ⟨_cWidth,cAd,cFlat,cMap,_cHead,_cOrdOne,_cRefOne,
    _cSecond,_cOrdTwo,_cRefTwo,_bThird,_bOrdThree,_bDelayThree,
    _cThird,_cOrdThree,cRefThree,cCell,_cFifth,bModes,_zeroZero⟩ :=
    eightData
  change Admissible Z Cold at cAd
  change carry Cold Z=0 at cFlat
  change (∀ j, nextColumns Cold Z j=Bold j) at cMap
  change carry Cold (Z-3)+carry Bold (Z-2)=1 at cRefThree
  have bPorts : Bold 3=9 ∧ carry Bold 4=0 ∧
      carry Bold (Z-4)=1 ∧ extended Bold Z (Z-4)=0 := by
    rcases bModes with first | second | third | fourth <;> omega
  have eleven : FourteenSixteenSecondElevenAt u :=
    held.1.1.1.1.1.1.1
  have growing := eleven.1.2 previous
  dsimp only [GrowingSixteenIntoSevenAt] at growing
  obtain ⟨_bRoom,_bWidth,bAd,bGrow,bMap,_bHead,_bOrdOne,
    _bSecond,_bOrdTwo,_bDelayOne,_bDelayTwo,_bThirdCell,_notZero⟩ := growing
  change Admissible Z Bold at bAd
  change carry Bold Z=1 at bGrow
  change (∀ j, nextColumns Bold Z j=Aold j) at bMap

  obtain ⟨cEmission,cOrdinary,cReflected⟩ := cCell
  obtain ⟨dEmission,dOrdinary,dReflected⟩ := dCell
  obtain ⟨eEmission,eOrdinary,eReflected⟩ := eCell
  obtain ⟨fEmission,fOrdinary,_fReflected⟩ := fCell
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
  change Eold 3=(F 3+1)%10+(F 3+carry F (Z-4))%10 at fEmission
  change carry F 4=(F 3+1)/10 at fOrdinary
  have cCut := carry_bounded Cold Z cAd.2.2.1 (Z-4) (by omega)
  have dCut := carry_bounded Dold Z dAd.2.2.1 (Z-4) (by omega)
  have eCut := carry_bounded Eold Z eAd.2.2.1 (Z-4) (by omega)
  have ePorts : Eold 3=9 ∧ carry Eold 4=0 ∧ carry Eold (Z-4)=1 := by omega
  have dPorts : Dold 3=9 ∧ carry Dold 4=0 ∧ carry Dold (Z-4)=1 := by omega
  have cPorts : Cold 3=9 ∧ carry Cold 4=0 ∧ carry Cold (Z-4)=1 := by omega
  have fOrdinaryZero : carry F 4=0 := by omega

  change oldBeta=1 ∧ oldGamma=1 ∧ F 3=4 ∧ 7≤F 4 ∧ F 4≤9 ∧
    carry F (Z-4)=0 ∧ Bold 3=9 ∧ carry Bold 4=0 ∧
    carry Bold (Z-4)=1 ∧ extended Bold Z (Z-4)=0 ∧
    (carry Bold (Z-5)=0 → F 4=9 ∧ Eold 4=18 ∧ Dold 4=17 ∧
      Cold 4=15 ∧ carry F (Z-5)=0 ∧ carry Eold (Z-5)=1 ∧
      carry Dold (Z-5)=1 ∧ Bold 4=10+carry Cold (Z-5) ∧
      Aold 4=carry Cold (Z-5))
  refine ⟨betaOne,gammaOne,fFour,fWindow.1,fWindow.2,fRefFourth,
    bPorts.1,bPorts.2.1,bPorts.2.2.1,bPorts.2.2.2,?_⟩
  intro chiZero
  have fFive := actual_flat_cell F Z 4 (Eold 4) fAd (by omega) fFlat (fMap 4)
  have eFive := actual_flat_cell Eold Z 4 (Dold 4) eAd (by omega) eFlat (eMap 4)
  have dFive := actual_flat_cell Dold Z 4 (Cold 4) dAd (by omega) dFlat (dMap 4)
  have cFive := actual_flat_cell Cold Z 4 (Bold 4) cAd (by omega) cFlat (cMap 4)
  have bFive := actual_grow_cell Bold Z 4 (Aold 4) bAd (by omega) bGrow (bMap 4)
  rcases fFive with ⟨_f4,_fL4,_fH4,_fL5,fH5,_fO4,fR4,fE4⟩
  rcases eFive with ⟨_e4,_eL4,_eH4,_eL5,eH5,_eO4,eR4,eE4⟩
  rcases dFive with ⟨_d4,_dL4,_dH4,_dL5,dH5,_dO4,dR4,dE4⟩
  rcases cFive with ⟨_c4,_cL4,_cH4,_cL5,cH5,_cO4,cR4,cE4⟩
  rcases bFive with ⟨_b4,_bL4,_bH4,_bL5,_bH5,_bO4,bR4,_bD4,bE4⟩
  have fNine : F 4=9 := by
    have alternatives : F 4=7 ∨ F 4=8 ∨ F 4=9 := by omega
    rcases alternatives with seven | eight | nine <;> omega
  have fNext : carry F (Z-5)=0 := by omega
  have eEighteen : Eold 4=18 := by omega
  have dSeventeen : Dold 4=17 ∧ carry Eold (Z-5)=1 := by omega
  have cFifteen : Cold 4=15 ∧ carry Dold (Z-5)=1 := by omega
  have bFifth : Bold 4=10+carry Cold (Z-5) := by omega
  have aFifth : Aold 4=carry Cold (Z-5) := by omega
  exact ⟨fNine,eEighteen,dSeventeen.1,cFifteen.1,fNext,
    dSeventeen.2,cFifteen.2,bFifth,aFifth⟩

theorem same_original_c14_eighteen_zero_older
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0) :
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
    C14EighteenZeroOlderAt u := by
  have old := same_original_c14_high_forward_refined u held secondOne previous
    epsilonZero alphaFourteen zero
  have fFour : ActualColumns (u-13) 3=4 :=
    (old.2.2.2.2 eighteen xiZero).2
  have window := original_eighteen_zero_four_fifth u held secondOne previous
    epsilonZero alphaFourteen zero eighteen xiZero fFour
  exact ⟨old,original_four_fifth_older_ports u held secondOne previous
    epsilonZero fFour window⟩

theorem same_original_c14_eighteen_old_zero_excluded
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
    (oldZero : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=0) :
    False := by
  have old := same_original_c14_high_forward_cuts u held secondOne previous
    epsilonZero alphaFourteen zero
  have profile := old.2.2
  dsimp only [C14HighForwardCutsAt] at profile
  have modes := profile.2 eighteen
  rcases modes.2.2 with low | high
  · have retained := (same_original_c14_eighteen_zero_older u held secondOne
      previous epsilonZero alphaFourteen zero eighteen low.1).2
    have olderOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 :=
      retained.1
    omega
  · omega

end Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne
