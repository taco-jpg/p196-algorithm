import P196.Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts

/- SOURCE_ONLY_UNCOMPILED.
The same supplied original history and the complete d9c forward record remain
first. In the A-fourth17/xi0 arm, the F-fourth3 case is excluded by the actual
fifth cells; F-fourth4 remains. Together with d9c's xi1 consequence this forces
the same Q reflected-fourth0 throughout the A-fourth17 arm.
No new raw17 premise, selector, return, or whole A17/C14 exclusion is added. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenZero

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts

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

private theorem original_seventeen_xi_zero_three_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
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
  change A 3=17 at seventeen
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
  have aDelay : extended A L (L-4)=7+kappa := by omega
  have tFourth : T 3=11 := by omega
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
  have sFourth : S 3=3 := by omega
  have sOrdinary : carry S 4=0 := by omega
  have rFourth : R 3=5 := by omega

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
  have lambdaZero : lambda=0 := by
    by_cases one : lambda=1
    · have incompatible := lambdaOne one
      omega
    · omega
  have rhoZero : rho=0 := by omega
  have sigmaOne : sigma=1 := by omega
  have qTen : Q 3=10 := by omega
  have pTwo : P 3=2 := by omega
  have pOrdinary : carry P 4=0 := by omega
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

  /- Each fifth cell uses its own source width. The genuine ordinary P
     inlet remains lambda=0; F reflected-fourth1 is supplied by the old rows. -/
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
  rcases pFive with ⟨_p4,_pL4,_pH4,_pL5,pH5,_pO4,pR4,_pD4,pE4⟩
  rcases gFive with ⟨_g4,_gL4,_gH4,_gL5,gH5,_gO4,gR4,_gD4,gE4⟩
  have tFifthLower : 7≤T 4 := by omega
  have tFifthBound : T 4≤9 := by omega
  have actualSmall : T 4=7 ∧ carry T (M-5)=0 ∧ S 4=15 ∧
      R 4=9 ∧ carry R (K-5)=0 := by omega
  have qFifth : Q 4=18 := by omega
  have pFifth : P 4=17+carry Q (N-5) := by omega
  have pRefFourth : carry P (N-4)=1 := by omega
  have pDelayFifth : extended P N (N-4)=3 := by omega
  have gFifth : G 4=10+carry Q (N-5) := by omega
  have gRefFourth : carry G (J-4)=1 := by omega
  have gDelayed := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayed
  have gDelayFifth : extended G J (J-4)=4 := by omega
  have fFifth : F 4=4+carry Q (N-5) := by omega
  have fFifthBound : F 4≤5 := by omega
  have fRefFifthBound := carry_bounded F Z fAd.2.2.1 (Z-5) (by omega)
  have fFourthTransition := (folded_carry_transition F Z 4 (by omega)
    fAd.2.2.2.1).2
  rw [show Z-1-4=Z-5 by omega] at fFourthTransition
  omega

theorem same_original_c14_seventeen_forward_zero
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17) :
    FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
    (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
      ActualColumns (u-13) 3=4) := by
  have old := same_original_c14_high_forward_cuts u held secondOne previous
    epsilonZero alphaFourteen zero
  have profile := old.2.2
  dsimp only [C14HighForwardCutsAt] at profile
  have modes := profile.1 seventeen
  have qZero : carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 := by
    rcases modes.2.2 with low | high
    · by_cases rOne : carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1
      · omega
      · have rZero : carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=0 := by
          omega
        have fThree : ActualColumns (u-13) 3=3 := by omega
        exact False.elim (original_seventeen_xi_zero_three_impossible u held
          secondOne previous epsilonZero alphaFourteen zero seventeen low.1 fThree)
    · exact high.2.1
  refine ⟨old.1,old.2.1,old.2.2,qZero,?_⟩
  intro xiZero
  rcases modes.2.2 with low | high <;> omega

theorem same_original_c14_seventeen_zero_three_excluded
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (fThree : ActualColumns (u-13) 3=3) : False :=
  original_seventeen_xi_zero_three_impossible u held secondOne previous
    epsilonZero alphaFourteen zero seventeen xiZero fThree

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenZero
