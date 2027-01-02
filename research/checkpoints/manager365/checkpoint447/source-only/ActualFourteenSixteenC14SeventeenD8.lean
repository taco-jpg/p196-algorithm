import P196.Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth
import P196.Direct196Nongrowth.ActualFourteenSixteenC14Ports
import P196.Agent104P620Witness.PalindromeBridge

/- SOURCE_ONLY_UNCOMPILED.
The repaired D8 exception remains explicit.
Under the SAME A17/xi0 history, its earlier Gold reflected cut0 forces
the actual A fifth coefficient10 and the sixth9 ordinary1/reflected0 alias.
The separate supplied C14 history bounds that SAME fifth coefficient by9.
Only their explicit SAME-row bridge removes this reflected-cut0 mode.
No original17 caller, new occurrence premise, return or whole D8 exclusion. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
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
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


open Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth
open Direct196Nongrowth.ActualFourteenSixteenC14Ports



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

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem actual_column_alignment
    (s K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 s) v K) :
    K=ActualWidth s ∧
      ∀ j, j<K → columnSum v K j=ActualColumns s j := by
  obtain ⟨e,represented,columns⟩ := actual_representation s
  have same := SevenColumnKernel.PalindromeBridge.canonical_unique canonical represented
  refine ⟨same.1,?_⟩
  intro j room
  have reflectedRoom : K-1-j<K := by omega
  calc
    columnSum v K j=columnSum e K j := by
      simp only [columnSum,reflected]
      rw [same.2 j room,same.2 (K-1-j) reflectedRoom]
    _=columnSum e (ActualWidth s) j := by rw [same.1]
    _=ActualColumns s j := columns j (by omega)

def SeventeenD8LowAt (u : Nat) : Prop :=
  let A := ActualColumns (u-20)
  let T := ActualColumns (u-19)
  let S := ActualColumns (u-18)
  let R := ActualColumns (u-17)
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let L := ActualWidth (u-20)
  let M := ActualWidth (u-18)
  let N := ActualWidth (u-15)
  6≤L ∧ L+1=M ∧ M+1=N ∧
  A 4=10 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
  carry A (L-4)=1 ∧ carry A (L-5)=0 ∧ carry A (L-6)=0 ∧
  T 4=9 ∧ T 5=0 ∧ S 4=9 ∧ S 5=2 ∧
  R 4=12 ∧ R 5=11 ∧ Q 4=5 ∧ Q 5=4 ∧ P 4=11 ∧ P 5=9

theorem same_c14_seventeen_fifth_le_nine
    (s K J : Nat) (v w c : Nat → Nat)
    (held : C14SuppliedRows s K J v w c)
    (seventeen : columnSum v K 3=17) :
    (C14SuppliedRows s K J v w c ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧
    columnSum v K 4≤9 := by
  have whole := same_c14_fourth_fifth s K J v w c held
    (Or.inr (Or.inl seventeen))
  let A := columnSum v K
  let W := columnSum w K
  let C := columnSum c J
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ held.cCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ held.wCanonical
  have width := held.width
  have room := whole.2.sourceRoom
  have cNext := carry_bounded C J cAd.2.2.1 (J-4) (by omega)
  have wNext := carry_bounded W K wAd.2.2.1 (K-5) (by omega)
  have modes := whole.2.fourthModes
  dsimp only [C14FourthModes] at modes
  change A 3=17 at seventeen
  have retained : W 3=8 ∧ carry W (K-4)=1 ∧
      extended C J (J-4)≤4 := by
    rcases modes with eight | low | high | eighteenLow | eighteenHigh <;> omega
  have sourceCell := whole.2.sourceFifth
  have middleCell := whole.2.middleFifth
  change carry C 5=(C 4+carry C 4)/10 ∧
    carry C (J-4)=(C 4+carry C (J-5))/10 ∧
    extended C J (J-5)=(C 4+carry C (J-5))%10 ∧
    W 4=(C 4+carry C 4)%10+extended C J (J-4) at sourceCell
  change carry W 5=W 4/10 ∧
    carry W (K-4)=(W 4+carry W (K-5))/10 ∧
    A 4=W 4%10+(W 4+carry W (K-5))%10 at middleCell
  have wUpper : W 4≤13 := by omega
  have aUpper : A 4≤9 := by omega
  exact ⟨whole,aUpper⟩

theorem same_actual_c14_seventeen_fifth_le_nine
    (s K J : Nat) (v w c : Nat → Nat)
    (held : C14SuppliedRows s K J v w c)
    (seventeen : ActualColumns s 3=17) :
    (C14SuppliedRows s K J v w c ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧
    K=ActualWidth s ∧ ActualColumns s 4≤9 := by
  have aligned := actual_column_alignment s K v held.aCanonical
  have width := held.width
  have room := held.room
  have third := aligned.2 3 (by omega)
  have fourth := aligned.2 4 (by omega)
  have actualSeventeen : columnSum v K 3=17 := by omega
  have whole := same_c14_seventeen_fifth_le_nine s K J v w c held actualSeventeen
  exact ⟨whole.1,aligned.1,by omega⟩

theorem same_original_c14_seventeen_zero_d8_low
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0) :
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
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧ OlderFourFifthAt u) ∧ OlderSixthAt u) ∧
    (ActualColumns (u-7) 5=18 →
      carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=0 →
      SeventeenD8LowAt u) := by
  have whole := same_original_c14_seventeen_zero_older_sixth u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  refine ⟨whole,?_⟩
  intro eighteen lowGold
  let A := ActualColumns (u-20)
  let T := ActualColumns (u-19)
  let S := ActualColumns (u-18)
  let R := ActualColumns (u-17)
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let L := ActualWidth (u-20)
  let M := ActualWidth (u-18)
  let K := ActualWidth (u-17)
  let N := ActualWidth (u-15)
  have originalSeventeen := seventeen
  have originalXiZero := xiZero
  simp only [Nat.sub_sub] at zero seventeen xiZero
  change carry S (M-2)=0 at zero
  change A 3=17 at seventeen
  change carry T (M-4)=0 at xiZero
  change Q 1=14 at alphaFourteen

  have old := whole.1.1
  have forward := old.1.2.2.1
  dsimp only [C14HighForwardCutsAt] at forward
  simp only [Nat.sub_sub] at forward
  have selected := forward.1 seventeen
  have lambdaZero : carry P (N-3)=0 := selected.1
  have rFourth : R 3=5 := by omega
  have selectedCuts := old.1.2.2.2.1 originalSeventeen
  have qRefFourth : carry Q (N-4)=0 := selectedCuts.1
  have rRefFourth : carry R (K-4)=1 := (selectedCuts.2 originalXiZero).1

  have six := whole.2
  dsimp only [OlderSixthAt] at six
  obtain ⟨_hLow,_hUpper,_hCut,_hDelay,_hNext,_hOrdinary,
    _qSix,_qNext,_qOrdinary,_pSix,_pFive,_pUpper,
    _high,_neutral,exceptional,_joint⟩ := six
  have exception := exceptional eighteen
  dsimp only [EighteenSixthAt] at exception
  obtain ⟨widths,_maps,_dPorts,_ePorts,_fPorts,_gPorts,pPorts,bits⟩ := exception
  have nRoom : 6≤N := widths.1
  obtain ⟨_lambdaBit,_rhoBit,_thetaBit,_zetaBit,lowZeta,_highZeta⟩ := bits
  have lowPorts := lowZeta lowGold
  have pSixth : P 5=9 := lowPorts.2.2.1
  obtain ⟨_pHead,_pSecond,_pThird,_pFourth,_pOrdFour,
    pFifthRaw,_pOrdFive,_pDelayFive,_pSixEmission⟩ := pPorts
  have pFifth : P 4=11 := by omega

  have fourData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at fourData
  obtain ⟨_qRoom,_qWidth,qAd,qFlat,qMap,_qHead,_qOrdOne,_qRefOne,
    _qRefTwo,_qOrdThree,_qFourthCell,qModes⟩ := fourData
  change Admissible N Q at qAd
  change carry Q N=0 at qFlat
  change (∀ j, nextColumns Q N j=P j) at qMap
  have qOrdFour : carry Q 4=1 := by
    rcases qModes with nine | fourteen <;> omega

  have full := held.2 secondOne previous epsilonZero
  have rHistory := full.1.1
  dsimp only [EightZeroFourHistoryPortsAt] at rHistory
  obtain ⟨rAd,rMap,_qRanges,rModes⟩ := rHistory
  change Admissible K R at rAd
  change (∀ j, nextColumns R K j=Q j) at rMap
  have rFlatData : carry R K=0 ∧ K=N ∧ carry R 4=0 := by
    rcases rModes with flat | growing
    · obtain ⟨flat,width,_head,_ordOne,_refOne,modes⟩ := flat
      rcases modes with nine | fourteen <;> omega
    · omega
  obtain ⟨rFlat,rWidth,rOrdFour⟩ := rFlatData
  have rAdN : Admissible N R := by simpa only [rWidth] using rAd
  have rMapN : ∀ j, nextColumns R N j=Q j := by
    simpa only [rWidth] using rMap
  have rFlatN : carry R N=0 := by simpa only [rWidth] using rFlat
  have rRefFourN : carry R (N-4)=1 := by
    simpa only [rWidth] using rRefFourth

  have fourteen := full.2 alphaFourteen
  have sHistory := fourteen.1.1
  have sSecond := fourteen.1.2.2
  have tHistory := fourteen.2.1
  have fourthHistory := fourteen.2.2.1
  dsimp only [TwoSevenSevenGrowingAt] at sHistory
  dsimp only [ElevenFiveFourteenPortsAt] at tHistory
  dsimp only [GrowingFourteenFourthAt] at fourthHistory
  simp only [Nat.sub_sub] at sHistory sSecond tHistory fourthHistory
  change S 1=5 at sSecond
  obtain ⟨_rRoom,mRoom,mWidth,sAd,sGrow,sMap,_sHead,_sOrdOne,
    _alphaBit,_betaBit,_etaBit,_sSecond,_sOrdTwo,_sOrdThree,sOrdFour,
    _sDelayOne,_sDelayTwo,_sRefFourth,sDelayFour,sModes⟩ := sHistory
  change 5≤M at mRoom
  change M+1=K at mWidth
  change Admissible M S at sAd
  change carry S M=1 at sGrow
  change (∀ j, nextColumns S M j=R j) at sMap
  change carry S 4=carry S (M-3) at sOrdFour
  change extended S M (M-4)=(S 3+carry S (M-4))%10 at sDelayFour
  have etaZero : carry S (M-3)=0 := by omega
  have sOrdFourZero : carry S 4=0 := by omega
  have sFourth : S 3=3 := by
    rcases sModes with low | firstHigh | secondHigh <;> omega
  have mRoomSix : 6≤M := by
    by_cases wide : 6≤M
    · exact wide
    · have narrow : M=5 := by omega
      have mirror := sAd.2.2.2.1 1 (by omega)
      rw [show M-1-1=3 by omega] at mirror
      omega

  obtain ⟨_tRoom,_tWidth,lRoom,lWidth,tAd,tFlat,tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,
    aAd,aGrow,aMap,_aHead,_aOrdOne,
    epsilonBit,deltaBit,_aZetaBit,kappaBit,_xiBit,
    aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_aThird,_aOrdThree,
    _aDelayThree,_sFourthEq,tOrdFour,_tRefFourth,
    _tFourthEq,aOrdFour,_aRefFourth,aDelayFour⟩ := tHistory
  change 4≤L at lRoom
  change L+1=M at lWidth
  change Admissible M T at tAd
  change carry T M=0 at tFlat
  change (∀ j, nextColumns T M j=S j) at tMap
  change Admissible L A at aAd
  change carry A L=1 at aGrow
  change (∀ j, nextColumns A L j=T j) at aMap
  change A 1=7+9*carry A (L-1) at aSecond
  change carry A (L-1)≤1 at epsilonBit
  change carry A (L-2)≤1 at deltaBit
  change carry A (L-4)≤1 at kappaBit
  change carry A 4=(A 3+carry A (L-2))/10 at aOrdFour
  change extended A L (L-4)=(A 3+carry A (L-4))%10 at aDelayFour
  have tFourth : T 3=11 := by omega
  have tOrdFourOne : carry T 4=1 := by omega
  have aOrdFourOne : carry A 4=1 := by omega
  have aDelayFourExact :
      extended A L (L-4)=7+carry A (L-4) := by omega
  have lRoomSix : 6≤L := by
    by_cases wide : 6≤L
    · exact wide
    · have narrow : L=5 := by omega
      have mirror := aAd.2.2.2.1 1 (by omega)
      rw [show L-1-1=3 by omega] at mirror
      omega

  /- Each row uses its own original width. The two flat rows R/Q use N;
     S/T use M; A uses L. Their fifth/sixth indices are4/5, and the
     adjacent reflected cuts are width-4,width-5,width-6. -/
  have qFive := actual_flat_cell Q N 4 (P 4) qAd
    (by omega) qFlat (qMap 4)
  have qSix := actual_flat_cell Q N 5 (P 5) qAd
    (by omega) qFlat (qMap 5)
  rcases qFive with ⟨_qFiveBound,_qFiveLo,_qFiveHi,_qFiveLoNext,qFiveHiNext,
    qFiveOrd,qFiveRef,qFiveEmit⟩
  rcases qSix with ⟨_qSixBound,_qSixLo,_qSixHi,_qSixLoNext,qSixHiNext,
    qSixOrd,qSixRef,qSixEmit⟩
  have qFivePorts : Q 4=5 ∧ carry Q 5=0 ∧ carry Q (N-5)=0 := by omega
  have qSixPorts : Q 5=4 ∧ carry Q 6=0 ∧ carry Q (N-6)=1 := by omega

  have rFive := actual_flat_cell R N 4 (Q 4) rAdN
    (by omega) rFlatN (rMapN 4)
  have rSix := actual_flat_cell R N 5 (Q 5) rAdN
    (by omega) rFlatN (rMapN 5)
  rcases rFive with ⟨_rFiveBound,_rFiveLo,_rFiveHi,_rFiveLoNext,rFiveHiNext,
    rFiveOrd,rFiveRef,rFiveEmit⟩
  rcases rSix with ⟨_rSixBound,_rSixLo,_rSixHi,_rSixLoNext,rSixHiNext,
    rSixOrd,rSixRef,rSixEmit⟩
  have rFivePorts : R 4=12 ∧ carry R 5=1 ∧ carry R (N-5)=1 := by omega
  have rSixPorts : R 5=11 ∧ carry R 6=1 ∧ carry R (N-6)=1 := by omega

  have sFive := actual_grow_cell S M 4 (R 4) sAd
    (by omega) sGrow (sMap 4)
  have sSix := actual_grow_cell S M 5 (R 5) sAd
    (by omega) sGrow (sMap 5)
  rcases sFive with ⟨sFiveBound,_sFiveLo,sFiveHi,_sFiveLoNext,sFiveHiNext,
    sFiveOrd,sFiveRef,sFiveDelay,sFiveEmit⟩
  rcases sSix with ⟨sSixBound,_sSixLo,_sSixHi,_sSixLoNext,sSixHiNext,
    sSixOrd,sSixRef,_sSixDelay,sSixEmit⟩
  have tFive := actual_flat_cell T M 4 (S 4) tAd
    (by omega) tFlat (tMap 4)
  have tSix := actual_flat_cell T M 5 (S 5) tAd
    (by omega) tFlat (tMap 5)
  rcases tFive with ⟨tFiveBound,_tFiveLo,_tFiveHi,_tFiveLoNext,tFiveHiNext,
    tFiveOrd,tFiveRef,tFiveEmit⟩
  rcases tSix with ⟨tSixBound,_tSixLo,_tSixHi,_tSixLoNext,tSixHiNext,
    tSixOrd,tSixRef,tSixEmit⟩
  have aFive := actual_grow_cell A L 4 (T 4) aAd
    (by omega) aGrow (aMap 4)
  have aSix := actual_grow_cell A L 5 (T 5) aAd
    (by omega) aGrow (aMap 5)
  rcases aFive with ⟨aFiveBound,_aFiveLo,_aFiveHi,_aFiveLoNext,aFiveHiNext,
    aFiveOrd,aFiveRef,aFiveDelay,aFiveEmit⟩
  rcases aSix with ⟨aSixBound,_aSixLo,_aSixHi,_aSixLoNext,aSixHiNext,
    aSixOrd,aSixRef,_aSixDelay,aSixEmit⟩

  have sFiveModes :
      (S 4=9 ∧ carry S 5=0 ∧ carry S (M-4)=0 ∧
        carry S (M-5)=0 ∧ extended S M (M-5)=9) ∨
      (S 4=18 ∧ carry S 5=1 ∧ carry S (M-4)=1 ∧
        extended S M (M-5)=8+carry S (M-5)) := by omega
  have result :
      A 4=10 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
      carry A (L-4)=1 ∧ carry A (L-5)=0 ∧ carry A (L-6)=0 ∧
      T 4=9 ∧ T 5=0 ∧ S 4=9 ∧ S 5=2 := by
    rcases sFiveModes with neutral | high
    · have sSixth : S 5=2 := by omega
      have tFifth : T 4=9 := by omega
      have tSixth : T 5=0 ∧ carry T (M-6)=1 := by omega
      have aModes :
          (A 4=1 ∧ carry A 5=0 ∧ carry A (L-4)=0 ∧
            extended A L (L-5)=1+carry A (L-5)) ∨
          (A 4=10 ∧ carry A 5=1 ∧ carry A (L-4)=1 ∧
            extended A L (L-5)=carry A (L-5)) := by omega
      have aFifth : A 4=10 ∧ carry A 5=1 ∧ carry A (L-4)=1 := by
        rcases aModes with small | ten <;> omega
      have aSixth : A 5=9 ∧ carry A 6=1 ∧
          carry A (L-5)=0 ∧ carry A (L-6)=0 := by omega
      exact ⟨aFifth.1,aSixth.1,aFifth.2.1,aSixth.2.1,aFifth.2.2,
        aSixth.2.2.1,aSixth.2.2.2,tFifth,tSixth.1,neutral.1,sSixth⟩
    · have tFifth : T 4=8 ∧ carry T 5=0 ∧ carry T (M-5)=1 := by omega
      have sSixth : S 5=2 ∨ S 5=11 := by omega
      have tSixthLower : 11≤T 5 := by
        rcases sSixth with low | high <;> omega
      have aModes :
          (A 4=0 ∧ carry A 5=0 ∧ carry A (L-4)=0 ∧
            extended A L (L-5)=carry A (L-5)) ∨
          (A 4=9 ∧ carry A 5=1 ∧ carry A (L-4)=1 ∧
            carry A (L-5)=1 ∧ extended A L (L-5)=0) := by omega
      have impossible : False := by
        rcases aModes with low | neutral <;> omega
      exact False.elim impossible
  change 6≤L ∧ L+1=M ∧ M+1=N ∧
    A 4=10 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
    carry A (L-4)=1 ∧ carry A (L-5)=0 ∧ carry A (L-6)=0 ∧
    T 4=9 ∧ T 5=0 ∧ S 4=9 ∧ S 5=2 ∧
    R 4=12 ∧ R 5=11 ∧ Q 4=5 ∧ Q 5=4 ∧ P 4=11 ∧ P 5=9
  obtain ⟨aFifth,aSixth,aOrdFive,aOrdSix,aRefFour,aRefFive,aRefSix,
    tFifth,tSixth,sFifth,sSixth⟩ := result
  exact ⟨lRoomSix,lWidth,by omega,aFifth,aSixth,aOrdFive,aOrdSix,
    aRefFour,aRefFive,aRefSix,tFifth,tSixth,sFifth,sSixth,
    rFivePorts.1,rSixPorts.1,qFivePorts.1,qSixPorts.1,pFifth,pSixth⟩

theorem same_supplied_c14_seventeen_zero_d8_next_cut
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    (((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧ OlderFourFifthAt u) ∧ OlderSixthAt u) ∧
    (ActualColumns (u-7) 5=18 →
      carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=0 →
      SeventeenD8LowAt u)) ∧
    ((C14SuppliedRows (u-20) K J v w c ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧
      (ActualColumns (u-7) 5=18 →
        carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=1)) := by
  have whole := same_original_c14_seventeen_zero_d8_low u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  have sameSeventeen : ActualColumns (u-20) 3=17 := by
    simpa only [Nat.sub_sub] using seventeen
  have bounded := same_actual_c14_seventeen_fifth_le_nine
    (u-20) K J v w c rows sameSeventeen
  refine ⟨whole,bounded.1,?_⟩
  intro eighteen
  have six := whole.1.2
  dsimp only [OlderSixthAt] at six
  obtain ⟨_hLow,_hUpper,_hCut,_hDelay,_hNext,_hOrdinary,
    _qSix,_qNext,_qOrdinary,_pSix,_pFive,_pUpper,
    _high,_neutral,exceptional,_joint⟩ := six
  have exception := exceptional eighteen
  dsimp only [EighteenSixthAt] at exception
  obtain ⟨_widths,_maps,_dPorts,_ePorts,_fPorts,_gPorts,_pPorts,bits⟩ := exception
  obtain ⟨_lambdaBit,_rhoBit,_thetaBit,zetaBit,_lowZeta,_highZeta⟩ := bits
  have notZero :
      carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)≠0 := by
    intro zeroGold
    have actualLow := whole.2 eighteen zeroGold
    dsimp only [SeventeenD8LowAt] at actualLow
    have actualBound := bounded.2.2
    omega
  omega

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8
