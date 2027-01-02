import P196.Direct196Nongrowth.ActualFourteenSixteenC14Ports

/- SOURCE_ONLY_UNCOMPILED.
The SAME supplied A8 history controls the fifth cells of Q->P->G->F.
Both genuine G9 reflected aliases remain in the exported four-way split.
The whole held/forward records and the original434 tuple are retained.
No A17/F-fourth4 window, new clock, width or carry-bit premise is used.
No original-count, C14 or P196 exclusion is claimed. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EightFifth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14Ports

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

def C14EightFifthAt (u : Nat) : Prop :=
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  5≤N ∧ N+1=J ∧ ActualWidth (u-13)=J+1 ∧
  Q 4≤3 ∧ carry Q 4=1 ∧
  P 3=7 ∧ carry P 4=0 ∧ carry P (N-4)=0 ∧
  extended P N (N-4)=7 ∧
  P 4=2*Q 4+1+carry Q (N-5) ∧ 1≤P 4 ∧ P 4≤8 ∧
  G 3=8 ∧ carry G 4=0 ∧ G 4=P 4+7 ∧ 8≤G 4 ∧ G 4≤15 ∧
  extended G J (J-4)=8+carry G (J-4) ∧
  F 4=G 4%10+8+carry G (J-4) ∧
  9≤F 4 ∧ F 4≤18 ∧ F 4≠15 ∧
  ((G 4=8 ∧ carry G (J-4)=0 ∧ F 4=16) ∨
   (G 4=9 ∧ carry G (J-4)=0 ∧ carry G (J-5)=0 ∧ F 4=17) ∨
   (G 4=9 ∧ carry G (J-4)=1 ∧ carry G (J-5)=1 ∧ F 4=18) ∨
   (10≤G 4 ∧ G 4≤15 ∧ carry G (J-4)=1 ∧ F 4+1=G 4))

theorem same_actual_c14_eight_fifth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (forward : C14EightForwardAt u) :
    FourteenEightZeroFourFourteenAt u ∧ C14EightForwardAt u ∧
      C14EightFifthAt u := by
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  let Z := ActualWidth (u-9)
  change Q 1=14 at alphaFourteen
  have forwardData := forward
  dsimp only [C14EightForwardAt] at forwardData
  obtain ⟨lambdaZero,_rFourth,_rRefFourth,sigmaZero,
    _tFifth,_sFifth,_rFifth,qFifthUpper,fFourth,_oldOne⟩ := forwardData
  change carry P (N-3)=0 at lambdaZero
  change carry Q (N-4)=0 at sigmaZero
  change Q 4≤3 at qFifthUpper
  change F 3=8 at fFourth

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
  change carry P 4=carry P (N-3) at pOrdFour
  change P 3+1=F 3+9*carry P (N-3) at pRelation
  have pThird : P 3=7 := by omega
  have pOrdinary : carry P 4=0 := by omega
  have gThird : G 3=8 := by omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨_oldRoom,_oldZeta,_dWidth,_dAd,_dFlat,_dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,_eAd,_eFlat,_eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    fWidth,_fAd,_fFlat,_fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,_dCell,_eCell,_fCell,
    _oldBetaZero,_oldGammaZero⟩ := zeroData
  change ActualWidth (u-13)=Z at fWidth
  change J+1=Z at gWidth
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap
  have fActualWidth : ActualWidth (u-13)=J+1 := by omega

  have qFive := actual_flat_cell Q N 4 (P 4) qAd
    (by omega) qFlat (qMap 4)
  have pFive := actual_grow_cell P N 4 (G 4) pAd
    (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell G J 4 (F 4) gAd
    (by omega) gGrow (gMap 4)
  rcases qFive with ⟨_q4,_qL4,_qH4,_qL5,qH5,_qO4,qR4,qE4⟩
  rcases pFive with ⟨_p4,_pL4,pH4,_pL5,pH5,_pO4,pR4,_pD4,pE4⟩
  rcases gFive with ⟨_g4,_gL4,gH4,_gL5,gH5,_gO4,gR4,_gD4,gE4⟩
  have pFifthEquation : P 4=2*Q 4+1+carry Q (N-5) := by omega
  have pFifthWindow : 1≤P 4 ∧ P 4≤8 := by omega
  have pRefFourth : carry P (N-4)=0 := by omega
  have pDelayFifth : extended P N (N-4)=7 := by omega
  have gFifthEquation : G 4=P 4+7 := by omega
  have gFifthWindow : 8≤G 4 ∧ G 4≤15 := by omega
  have gDelayed := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayed
  have gDelayFifth : extended G J (J-4)=8+carry G (J-4) := by omega
  have fFifthEquation : F 4=G 4%10+8+carry G (J-4) := by omega
  have fFifthWindow : 9≤F 4 ∧ F 4≤18 ∧ F 4≠15 := by omega
  have actualModes :
      (G 4=8 ∧ carry G (J-4)=0 ∧ F 4=16) ∨
      (G 4=9 ∧ carry G (J-4)=0 ∧ carry G (J-5)=0 ∧ F 4=17) ∨
      (G 4=9 ∧ carry G (J-4)=1 ∧ carry G (J-5)=1 ∧ F 4=18) ∨
      (10≤G 4 ∧ G 4≤15 ∧ carry G (J-4)=1 ∧ F 4+1=G 4) := by
    by_cases eight : G 4=8
    · exact Or.inl ⟨eight,by omega,by omega⟩
    · by_cases nine : G 4=9
      · by_cases low : carry G (J-4)=0
        · exact Or.inr (Or.inl ⟨nine,low,by omega,by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨nine,by omega,by omega,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩))
  refine ⟨held,forward,?_⟩
  change 5≤N ∧ N+1=J ∧ ActualWidth (u-13)=J+1 ∧
    Q 4≤3 ∧ carry Q 4=1 ∧
    P 3=7 ∧ carry P 4=0 ∧ carry P (N-4)=0 ∧
    extended P N (N-4)=7 ∧
    P 4=2*Q 4+1+carry Q (N-5) ∧ 1≤P 4 ∧ P 4≤8 ∧
    G 3=8 ∧ carry G 4=0 ∧ G 4=P 4+7 ∧ 8≤G 4 ∧ G 4≤15 ∧
    extended G J (J-4)=8+carry G (J-4) ∧
    F 4=G 4%10+8+carry G (J-4) ∧
    9≤F 4 ∧ F 4≤18 ∧ F 4≠15 ∧
    ((G 4=8 ∧ carry G (J-4)=0 ∧ F 4=16) ∨
     (G 4=9 ∧ carry G (J-4)=0 ∧ carry G (J-5)=0 ∧ F 4=17) ∨
     (G 4=9 ∧ carry G (J-4)=1 ∧ carry G (J-5)=1 ∧ F 4=18) ∨
     (10≤G 4 ∧ G 4≤15 ∧ carry G (J-4)=1 ∧ F 4+1=G 4))
  exact ⟨nRoom,pWidth,fActualWidth,qFifthUpper,qOrdinary,pThird,
    pOrdinary,pRefFourth,pDelayFifth,pFifthEquation,
    pFifthWindow.1,pFifthWindow.2,gThird,gOrdFour,gFifthEquation,
    gFifthWindow.1,gFifthWindow.2,gDelayFifth,fFifthEquation,
    fFifthWindow.1,fFifthWindow.2.1,fFifthWindow.2.2,actualModes⟩

theorem same_original_c14_eight_fifth
    (u J : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) J v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eight : ActualColumns ((u-17)-3) 3=8) :
    (FourteenEightZeroFourFourteenAt u ∧
    C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) J v w c ∧
    C14FourthFifthAt (ActualWidth ((u-17)-3)) J
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c J) ∧
    C14EightForwardAt u) ∧ C14EightFifthAt u := by
  have whole := same_original_c14_eight_forward u J v w c held secondOne
    previous epsilonZero alphaFourteen rows columns zero eight
  exact ⟨whole,(same_actual_c14_eight_fifth u held secondOne previous
    epsilonZero alphaFourteen whole.2.2.2).2.2⟩

end Direct196Nongrowth.ActualFourteenSixteenC14EightFifth
