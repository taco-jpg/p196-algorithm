import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero

/- SOURCE_ONLY_UNCOMPILED.
The literal complete98a supplied result remains first. The A17-oldH0 arm is
excluded by its actual lambda0/sigma0 Q→P→G→F fifth cells and the same old
F→E reflected-cut contradiction. The old rho1/F-fourth4 fields remain in
the retained A17 conditional. No A18 lambda1 calculation is substituted.
A18-oldH1 and both old-B next-cut alternatives remain unchanged in their
separate source. No raw17 transport, selector, or global exclusion. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenZero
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

private theorem original_lambda_zero_four_fifth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0)
    (sigmaZero : carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0)
    (fFour : ActualColumns (u-13) 3=4) :
    5≤ActualColumns (u-13) 4 ∧ ActualColumns (u-13) 4≤9 := by
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  let Z := ActualWidth (u-9)
  let lambda := carry P (N-3)
  let sigma := carry Q (N-4)
  change Q 1=14 at alphaFourteen
  change lambda=0 at lambdaZero
  change sigma=0 at sigmaZero
  change F 3=4 at fFour
  have flatFour := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at flatFour
  obtain ⟨nRoom,_qWidth,qAd,qFlat,qMap,_qHead,_qOrdOne,
    _qRefOne,_qRefTwo,_qOrdThree,_qFourth,qModes⟩ := flatFour
  change 5≤N at nRoom
  change Admissible N Q at qAd
  change carry Q N=0 at qFlat
  change (∀ j, nextColumns Q N j=P j) at qMap
  have qOrdinary : carry Q 4=1 := by
    rcases qModes with nine | fourteen <;> omega
  have nine := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at nine
  obtain ⟨_pRoom,pWidth,pAd,pGrow,pMap,_pHead,_pSecond,_pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,
    _pDelayOne,_pDelayTwo,_pDelayThree,_gFourth,_pFourthOrdinary,
    _pRefFourth,pDelayFour,_fLower,_fUpper,gFourth,
    gOrdFour,_gRefThree,_fgBound,pOrdFour,pRelation⟩ := nine
  change N+1=J at pWidth
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  change extended P N (N-4)=(P 3+carry P (N-4))%10 at pDelayFour
  change G 3=F 3 at gFourth
  change carry G 4=0 at gOrdFour
  change carry P 4=lambda at pOrdFour
  change P 3+1=F 3+9*lambda at pRelation
  have pThree : P 3=3 := by omega
  have pOrdinary : carry P 4=0 := by omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨_oldRoom,_oldZeta,_dWidth,_dAd,_dFlat,_dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,_eAd,_eFlat,_eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    _fWidth,fAd,_fFlat,_fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,_dCell,_eCell,_fCell,
    _oldBetaZero,_oldGammaZero⟩ := zeroData
  change Admissible Z F at fAd
  change J+1=Z at gWidth
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap
  have earlier := (same_original_earlier_fourth_ports u held secondOne
    previous epsilonZero).2
  dsimp only [EarlierFourthPortsAt] at earlier
  have fRefFourth : carry F (Z-4)=0 := by
    rcases earlier with low | middle | high <;> omega

  /- Q ordinary fifth1 and P ordinary fifth0 are distinct actual inlets.
     P-fifth9 retains both of its reflected-next aliases. -/
  have qFive := actual_flat_cell Q N 4 (P 4) qAd (by omega) qFlat (qMap 4)
  have pFive := actual_grow_cell P N 4 (G 4) pAd (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell G J 4 (F 4) gAd (by omega) gGrow (gMap 4)
  rcases qFive with ⟨_q4,_qL4,_qH4,_qL5,qH5,_qO4,qR4,qE4⟩
  rcases pFive with ⟨_p4,_pL4,pH4,_pL5,pH5,_pO4,pR4,_pD4,pE4⟩
  rcases gFive with ⟨_g4,_gL4,gH4,_gL5,gH5,_gO4,gR4,_gD4,gE4⟩
  have qFifthBound : Q 4≤9 := by omega
  have pFifthWindow : 1≤P 4 ∧ P 4≤18 := by omega
  have pDelayFifth : extended P N (N-4)=3+carry P (N-4) := by omega
  have gFifthWindow : 4≤G 4 ∧ G 4≤13 := by omega
  have gDelayed := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayed
  have gDelayFifth : extended G J (J-4)=4+carry G (J-4) := by omega
  have fNext := carry_bounded F Z fAd.2.2.1 (Z-5) (by omega)
  have fReflected := (folded_carry_transition F Z 4 (by omega)
    fAd.2.2.2.1).2
  rw [show Z-1-4=Z-5 by omega] at fReflected
  change 5≤F 4 ∧ F 4≤9
  omega

private theorem original_four_fifth_low_old_zero_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (fWindow : 5≤ActualColumns (u-13) 4 ∧ ActualColumns (u-13) 4≤9)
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
  change 5≤F 4 ∧ F 4≤9 at fWindow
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
  have eLower : 10≤E 4 := by omega
  have eNext := carry_bounded E Z eAd.2.2.1 (Z-5) (by omega)
  have eFourth := (folded_carry_transition E Z 4 (by omega)
    eAd.2.2.2.1).2
  rw [show Z-1-4=Z-5 by omega] at eFourth
  omega

theorem same_original_c14_seventeen_old_zero_excluded
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (oldZero : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=0) :
    False := by
  have improved := same_original_c14_seventeen_forward_zero u held secondOne
    previous epsilonZero alphaFourteen zero seventeen
  have profile := improved.2.2.1
  dsimp only [C14HighForwardCutsAt] at profile
  have modes := profile.1 seventeen
  have lambdaZero := modes.1
  have sigmaZero := improved.2.2.2.1
  rcases modes.2.2 with low | high
  · have actualFour := improved.2.2.2.2 low.1
    have window := original_lambda_zero_four_fifth u held secondOne previous
      epsilonZero alphaFourteen lambdaZero sigmaZero actualFour.2
    exact original_four_fifth_low_old_zero_impossible u held secondOne
      previous epsilonZero actualFour.2 window oldZero
  · omega

theorem same_original_c14_seventeen_older_one
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0) :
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
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1) := by
  have old := same_original_c14_high_forward_refined u held secondOne previous
    epsilonZero alphaFourteen zero
  refine ⟨old,?_⟩
  intro seventeen
  have hAd : Admissible (ActualWidth (u-7)) (ActualColumns (u-7)) :=
    previous.2.1
  have bit := carry_bounded (ActualColumns (u-7)) (ActualWidth (u-7))
    hAd.2.2.1 (ActualWidth (u-7)-2) (by omega)
  by_cases oldZero : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=0
  · exact False.elim (same_original_c14_seventeen_old_zero_excluded u held
      secondOne previous epsilonZero alphaFourteen zero seventeen oldZero)
  · omega

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne
