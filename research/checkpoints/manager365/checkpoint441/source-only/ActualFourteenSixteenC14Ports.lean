import P196.Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

/- SOURCE_ONLY_UNCOMPILED.
The supplied C14 arm uses the SAME actual C -> W -> A rows.
All original-history fields remain in the supplied parent record.
The fifth-cell consequence excludes A-fourth8 with reflected-fourth0.
The complete original enclosing records additionally force F-fourth8 and the
old H reflected-second1 in that arm. F-fourth is never assumed to equal9.
The C14 arm with old H reflected-second0 is excluded only when A-fourth8;
the whole C14 arm and all other alternatives remain open. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14Ports

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open P196.Research.Actual196OuterTenTemporalEntry

open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive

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

structure C14SuppliedRows
    (s K J : Nat) (v w u : Nat → Nat) : Prop where
  aCanonical : Canonical (orbit 196 s) v K
  wCanonical : Canonical (orbit 196 (s-1)) w K
  cCanonical : Canonical (orbit 196 (s-2)) u J
  wMap : SameIncomingDigits w v K K
  cMap : SameIncomingDigits u w J K
  cImage : SevenImageModes J K u w
  width : J+1=K
  room : 4≤J
  wFlat : carry (columnSum w K) K=0
  cGrow : carry (columnSum u J) J=1
  wHead : columnSum w K 0=7
  wSecond : columnSum w K 1=8
  cHead : columnSum u J 0=16
  cSecond : columnSum u J 1=10
  aThird : columnSum v K 2=12
  wThird : columnSum w K 2=6
  cThird : columnSum u J 2=14
  wOrdThree : carry (columnSum w K) 3=0
  wRefTwo : carry (columnSum w K) (K-2)=0
  wRefThree : carry (columnSum w K) (K-3)=0
  cOrdOne : carry (columnSum u J) 1=1
  cOrdTwo : carry (columnSum u J) 2=1
  cOrdThree : carry (columnSum u J) 3=1
  cRefOne : carry (columnSum u J) (J-1)=1
  cRefTwo : carry (columnSum u J) (J-2)=1

def C14FourthModes (K J : Nat) (A W C : Nat → Nat) : Prop :=
    (A 3=8 ∧ W 3=4 ∧ carry W (K-4)=0 ∧
      C 3=9 ∧ carry C 4=1 ∧ carry C (J-3)=0 ∧
      carry C (J-4)=0 ∧ extended C J (J-4)=9) ∨
    (A 3=17 ∧ W 3=8 ∧ carry W (K-4)=1 ∧
      C 3=3 ∧ carry C 4=0 ∧ carry C (J-3)=0 ∧
      extended C J (J-4)=3+carry C (J-4)) ∨
    (A 3=17 ∧ W 3=8 ∧ carry W (K-4)=1 ∧
      C 3=12 ∧ carry C 4=1 ∧ carry C (J-3)=1 ∧
      extended C J (J-4)=2+carry C (J-4)) ∨
    (A 3=18 ∧ W 3=9 ∧ carry W (K-4)=0 ∧
      C 3=4 ∧ carry C 4=0 ∧ carry C (J-3)=0 ∧
      extended C J (J-4)=4+carry C (J-4)) ∨
    (A 3=18 ∧ W 3=9 ∧ carry W (K-4)=0 ∧
      C 3=13 ∧ carry C 4=1 ∧ carry C (J-3)=1 ∧
      extended C J (J-4)=3+carry C (J-4))

structure C14FourthFifthAt (K J : Nat) (A W C : Nat → Nat) : Prop where
  sourceRoom : 7≤J
  middleOrdFour : carry W 4=0
  fourthModes : C14FourthModes K J A W C
  sourceFifth :
    carry C 5=(C 4+carry C 4)/10 ∧
    carry C (J-4)=(C 4+carry C (J-5))/10 ∧
    extended C J (J-5)=(C 4+carry C (J-5))%10 ∧
    W 4=(C 4+carry C 4)%10+extended C J (J-4)
  middleFifth :
    carry W 5=W 4/10 ∧
    carry W (K-4)=(W 4+carry W (K-5))/10 ∧
    A 4=W 4%10+(W 4+carry W (K-5))%10
  targetFifthReflected :
    carry A (K-4)=(A 4+carry A (K-5))/10
  eightFifth : A 3=8 →
    8≤J ∧ C 4=9 ∧ carry C 5=1 ∧ carry C (J-5)=0 ∧
    W 4=9 ∧ carry W 5=0 ∧ carry W (K-5)=0 ∧
    A 4=18 ∧ carry A (K-4)=1

theorem same_c14_fourth_fifth
    (s K J : Nat) (v w u : Nat → Nat)
    (held : C14SuppliedRows s K J v w u)
    (fourth : columnSum v K 3=8 ∨ columnSum v K 3=17 ∨
      columnSum v K 3=18) :
    C14SuppliedRows s K J v w u ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum u J) := by
  let A := columnSum v K
  let W := columnSum w K
  let C := columnSum u J
  have aAd : Admissible K A :=
    NormalizationBridge.canonical_admissible _ _ _ held.aCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ held.wCanonical
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ held.cCanonical
  have width := held.width
  have initialRoom := held.room
  have cSecond := held.cSecond
  have cThird := held.cThird
  change C 1=10 at cSecond
  change C 2=14 at cThird
  have wOrdThree := held.wOrdThree
  have wRefThree := held.wRefThree
  have cOrdThree := held.cOrdThree
  have cRoom : 5≤J := by
    by_cases narrow : J=4
    · have symmetric := cAd.2.2.2.1 1 (by omega)
      rw [show J-1-1=2 by omega] at symmetric
      change C 1=10 at cSecond
      change C 2=14 at cThird
      omega
    · omega
  have cDelayThree := folded_delay_update C J 2 (by omega) cAd.2.2.2.1
  change extended C J (J-3)=(C 2+carry C (J-3))%10 at cDelayThree
  have cBitThree := held.cMap.carry_bounds (J-3) (by omega)
  have cDelay : extended C J (J-3)=4+carry C (J-3) := by
    change C 2=14 at cThird
    omega
  have wThree := actual_flat_cell W K 3 (A 3) wAd (by omega) held.wFlat
    (held.wMap.columns 3 (by omega))
  have cThree := actual_grow_cell C J 3 (W 3) cAd (by omega) held.cGrow
    (held.cMap.columns 3 (by omega))
  rcases wThree with ⟨wA3,_wL3,_wH3,wL4,wH4,wO3,wR3,wE3⟩
  rcases cThree with ⟨cA3,_cL3,_cH3,cL4,cH4,cO3,cR3,cD3,cE3⟩
  change carry W 3=0 at wOrdThree
  change carry W (K-3)=0 at wRefThree
  change carry C 3=1 at cOrdThree
  change A 3=8 ∨ A 3=17 ∨ A 3=18 at fourth

  have modes : C14FourthModes K J A W C := by
    dsimp only [C14FourthModes]
    rcases fourth with eight | seventeen | eighteen
    · left
      omega
    · have choices : C 3=3 ∨ C 3=12 := by omega
      rcases choices with low | high
      · right; left; omega
      · right; right; left; omega
    · have choices : C 3=4 ∨ C 3=13 := by omega
      rcases choices with low | high
      · right; right; right; left; omega
      · right; right; right; right; omega
  have cFourthCases : C 3=3 ∨ C 3=4 ∨ C 3=9 ∨ C 3=12 ∨ C 3=13 := by
    rcases modes with mode | mode | mode | mode | mode <;> omega
  have wide : 7≤J := by
    by_cases five : J=5
    · have symmetric := cAd.2.2.2.1 1 (by omega)
      rw [show J-1-1=3 by omega] at symmetric
      change C 1=10 at cSecond
      rcases cFourthCases with low | low | low | high | high <;> omega
    · by_cases six : J=6
      · have symmetric := cAd.2.2.2.1 2 (by omega)
        rw [show J-1-2=3 by omega] at symmetric
        change C 2=14 at cThird
        rcases cFourthCases with low | low | low | high | high <;> omega
      · omega
  have wOrdFour : carry W 4=0 := by
    rcases modes with mode | mode | mode | mode | mode <;> omega
  have cFour := actual_grow_cell C J 4 (W 4) cAd (by omega) held.cGrow
    (held.cMap.columns 4 (by omega))
  have wFour := actual_flat_cell W K 4 (A 4) wAd (by omega) held.wFlat
    (held.wMap.columns 4 (by omega))
  rcases cFour with ⟨cA4,_cL4,_cH4,_cL5,cH5,cO4,cR4,cD4,cE4⟩
  rcases wFour with ⟨wA4,_wL4,_wH4,_wL5,wH5,wO4,wR4,wE4⟩
  rw [wOrdFour,Nat.add_zero] at wO4 wE4
  have aFifthReflected := (folded_carry_transition A K 4 (by omega)
    aAd.2.2.2.1).2
  rw [show K-1-4=K-5 by omega] at aFifthReflected
  have aRefFive := carry_bounded A K aAd.2.2.1 (K-5) (by omega)
  refine ⟨held,wide,wOrdFour,modes,⟨cO4,cR4,cD4,cE4⟩,
    ⟨wO4,wR4,wE4⟩,aFifthReflected,?_⟩
  intro eight
  have chosen : W 3=4 ∧ carry W (K-4)=0 ∧ C 3=9 ∧
      carry C 4=1 ∧ carry C (J-3)=0 ∧
      carry C (J-4)=0 ∧ extended C J (J-4)=9 := by
    rcases modes with mode | mode | mode | mode | mode <;> omega
  have moreRoom : 8≤J := by
    by_cases seven : J=7
    · have centered := cAd.2.2.2.2 3 (by omega) (by omega)
      have odd : C 3=9 := chosen.2.2.1
      rw [odd] at centered
      omega
    · omega
  have actualFifth : C 4=9 ∧ carry C 5=1 ∧ carry C (J-5)=0 ∧
      W 4=9 ∧ carry W 5=0 ∧ carry W (K-5)=0 ∧
      A 4=18 ∧ carry A (K-4)=1 := by
    omega
  exact ⟨moreRoom,actualFifth⟩

def C14EightForwardAt (u : Nat) : Prop :=
  let r := u-17
  let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let H := ActualColumns (u-7)
  let N := ActualWidth (u-15)
  let M := ActualWidth (r-1)
  let K := ActualWidth r
  carry P (N-3)=0 ∧ R 3=6 ∧
  carry R (K-4)=1 ∧ carry Q (N-4)=0 ∧
  T 4=17 ∧ S 4=15+carry T (M-5) ∧
  R 4=10+carry T (M-5) ∧ Q 4≤3 ∧ F 3=8 ∧
  carry H (ActualWidth (u-7)-2)=1

theorem same_original_c14_eight_forward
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
    FourteenEightZeroFourFourteenAt u ∧
    C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) J v w c ∧
    C14FourthFifthAt (ActualWidth ((u-17)-3)) J
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c J) ∧
    C14EightForwardAt u := by
  let r := u-17
  let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let H := ActualColumns (u-7)
  let N := ActualWidth (u-15)
  let K := ActualWidth r
  let M := ActualWidth (r-1)
  let L := ActualWidth (r-3)
  let lambda := carry P (N-3)
  let beta := carry S (M-2)
  let eta := carry S (M-3)
  let delta := carry A (L-2)
  let zeta := carry A (L-3)
  let kappa := carry A (L-4)
  let xi := carry T (M-4)
  change beta=0 at zero
  change A 3=8 at eight
  have full := held.2 secondOne previous epsilonZero
  have inner := full.2 alphaFourteen
  have outer := full.1.1
  have flatFour := held.1.1.1.2 secondOne previous epsilonZero
  have nine := held.1.1.1.1.2 secondOne previous epsilonZero
  have oldZero := held.1.1.1.1.1.2 secondOne previous epsilonZero
  have width := rows.width
  have rowRoom := rows.room
  have canonicalEight : columnSum v L 3=8 :=
    (columns 3 (by omega)).trans eight
  have core := same_c14_fourth_fifth (r-3) L J v w c rows (Or.inl canonicalEight)
  have fifth := core.2.eightFifth canonicalEight
  have sourceWide := core.2.sourceRoom
  have alignedCarry := carry_congr_upto (columnSum v L) A L columns
    (L-4) (by omega)
  have alignedFifth := columns 4 (by omega)
  obtain ⟨_sourceEight,_cFifth,_cOrdFifth,_cRefFifth,_wFifth,
    _wOrdFifth,_wRefFifth,aFifthCanonical,aRefFourthCanonical⟩ := fifth
  have aFifth : A 4=18 := by omega
  have aRefFourth : kappa=1 := by omega

  have ports := inner.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at ports
  rw [show r-1-1=r-2 by omega,show r-1-2=r-3 by omega] at ports
  obtain ⟨_mRoom,_tWidth,aRoom,aWidth,tAd,tFlat,tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,aAd,aGrow,aMap,_aHead,_aOrdOne,
    _epsilonBound,deltaBound,zetaBound,kappaBound,xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,aThird,_aOrdThree,
    aDelayThree,_tFourth,tOrdFour,_tRefFour,aFourth,aOrdFour,
    aRefFour,aDelayFour⟩ := ports
  change 4≤L at aRoom
  change L+1=M at aWidth
  change Admissible M T at tAd
  change carry T M=0 at tFlat
  change (∀ j, nextColumns T M j=S j) at tMap
  change Admissible L A at aAd
  change carry A L=1 at aGrow
  change (∀ j, nextColumns A L j=T j) at aMap
  change delta≤1 at deltaBound
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change xi≤1 at xiBound
  change A 2=3+5*beta+9*delta at aThird
  change extended A L (L-3)+delta=3+5*beta+zeta at aDelayThree
  change carry T 4=(T 3+1)/10 at tOrdFour
  change T 3=(A 3+delta)%10+extended A L (L-3) at aFourth
  change carry A 4=(A 3+delta)/10 at aOrdFour
  change zeta=(A 3+kappa)/10 at aRefFour
  change extended A L (L-4)=(A 3+kappa)%10 at aDelayFour
  have aTwelve : A 2=12 := (columns 2 (by omega)).symm.trans rows.aThird
  have actualAState : delta=1 ∧ zeta=0 ∧ carry A 4=0 ∧
      extended A L (L-4)=9 ∧ T 3=11 ∧ carry T 4=1 := by omega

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
    rcases sModes with mode | mode | mode <;> omega
  have boundary := inner.2.2.1
  dsimp only [GrowingFourteenFourthAt] at boundary
  obtain ⟨sameEta,_tOrdinary,balance,_range,_high⟩ := boundary
  change eta=beta at sameEta
  change S 3+19=2*T 3+xi+20*beta at balance
  have etaZero : eta=0 := by omega
  have sOrdinaryFourth : carry S 4=0 := by omega

  dsimp only [EightZeroFourHistoryPortsAt] at outer
  obtain ⟨rAd,rMap,_qRanges,rCases⟩ := outer
  change Admissible K R at rAd
  change (∀ j, nextColumns R K j=Q j) at rMap
  have rPhysical : carry R K=0 ∧ K=N ∧ carry R 4=0 ∧
      carry R (K-3)=0 ∧ 5≤R 3 ∧ R 3≤9 ∧
      4*R 3+2*carry R (K-4)+carry Q (N-4)=F 3+18+9*lambda ∧
      (lambda=1 → 7≤R 3) := by
    rcases rCases with flat | grown
    · rcases flat with ⟨rFlat,rWidth,_rHead,_rOrdOne,_rRefOne,choices⟩
      rcases choices with nineCase | fourteenCase
      · have wrong := nineCase.1
        change Q 1=9 at wrong
        change Q 1=14 at alphaFourteen
        omega
      · rcases fourteenCase with ⟨_qSecond,_rSecond,_rThird,_rOrdTwo,
          _rOrdThree,_rRefTwo,rRefThree,rLower,rUpper,rOrdFour,
          _qFourth,joint,_lambdaZero,lambdaOne,_growing⟩
        exact ⟨rFlat,rWidth,rOrdFour,rRefThree,rLower,rUpper,joint,lambdaOne⟩
    · rcases grown with ⟨_rGrowing,_rWidth,_rRoom,qNine,_rest⟩
      change Q 1=9 at qNine
      change Q 1=14 at alphaFourteen
      omega
  obtain ⟨rFlat,rWidth,rOrdFour,_rRefThree,_rLower,_rUpper,joint,lambdaOne⟩ :=
    rPhysical
  dsimp only [EightZeroFlatFourPortsAt] at flatFour
  obtain ⟨_nRoom,_qWidth,qAd,_qFlat,_qMap,_qHead,_qOrdOne,
    _qRefOne,_qRefTwo,_qOrdThree,_qFourth,_qModes⟩ := flatFour
  change Admissible N Q at qAd
  dsimp only [EightZeroNinePortsAt] at nine
  obtain ⟨_pRoom,_pWidth,pAd,_rest⟩ := nine
  change Admissible N P at pAd
  have lambdaBound : lambda≤1 :=
    carry_bounded P N pAd.2.2.1 (N-3) (by omega)

  have aFive := actual_grow_cell A L 4 (T 4) aAd (by omega) aGrow (aMap 4)
  have tFive := actual_flat_cell T M 4 (S 4) tAd (by omega) tFlat (tMap 4)
  have sFive := actual_grow_cell S M 4 (R 4) sAd (by omega) sGrow (sMap 4)
  have rFive := actual_flat_cell R K 4 (Q 4) rAd (by omega) rFlat (rMap 4)
  rcases aFive with ⟨_a4,_aL4,_aH4,_aL5,_aH5,_aO4,_aR4,_aD4,aE4⟩
  rcases tFive with ⟨_t4,_tL4,_tH4,_tL5,tH5,_tO4,tR4,tE4⟩
  rcases sFive with ⟨_s4,_sL4,_sH4,_sL5,sH5,_sO4,sR4,_sD4,sE4⟩
  rcases rFive with ⟨_r4,_rL4,_rH4,_rL5,rH5,_rO4,rR4,rE4⟩
  have tFifth : T 4=17 := by omega
  have xiOne : xi=1 := by omega
  have sFourth : S 3=4 := by omega
  have rFourth : R 3=6 := by omega
  have sFifth : S 4=15+carry T (M-5) := by omega
  have sRefFourth : carry S (M-4)=1 := by omega
  have sDelayFifth : extended S M (M-4)=5 := by omega
  have rFifth : R 4=10+carry T (M-5) := by omega
  have rRefFourth : carry R (K-4)=1 := by omega
  have qFifth : Q 4≤3 := by omega
  have qReflected := (folded_carry_transition Q N 4 (by omega)
    qAd.2.2.2.1).2
  rw [show N-1-4=N-5 by omega] at qReflected
  have qRefFive := carry_bounded Q N qAd.2.2.1 (N-5) (by omega)
  have qRefFourth : carry Q (N-4)=0 := by omega
  have lambdaZero : lambda=0 := by
    by_cases isOne : lambda=1
    · have impossible := lambdaOne isOne
      omega
    · omega
  have fFourth : F 3=8 := by omega

  /- The old H beta is a different actual reflected cut from the S beta.
     Its zero arm excludes F-fourth8, so only its one arm remains. -/
  dsimp only [EightZeroPortsAt] at oldZero
  obtain ⟨_room,_zeta,_dWidth,_dAd,_dFlat,_dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,_eAd,_eFlat,_eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    _fWidth,_fAd,_fFlat,_fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,_gAd,_gGrow,_gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,_dFourth,_eFourth,_fFourthCell,
    oldBetaZero,_oldGammaZero⟩ := oldZero
  have oldNotZero : carry H (ActualWidth (u-7)-2)≠0 := by
    intro oldZeroCut
    have oldModes := oldBetaZero oldZeroCut
    rcases oldModes.2.2.2.2 with low | high
    · have three := low.2.1
      change F 3=3 at three
      omega
    · have choices := high.2.1
      change F 3=4 ∨ F 3=9 at choices
      rcases choices with four | nine <;> omega
  have oldImage := previous
  dsimp only [GrowingFifteenPreviousAt] at oldImage
  obtain ⟨_oldRoom,oldAd,_oldRest⟩ := oldImage
  change Admissible (ActualWidth (u-7)) H at oldAd
  have oldBound := carry_bounded H (ActualWidth (u-7)) oldAd.2.2.1
    (ActualWidth (u-7)-2) (by omega)
  have oldOne : carry H (ActualWidth (u-7)-2)=1 := by omega
  exact ⟨held,rows,core.2,lambdaZero,rFourth,rRefFourth,qRefFourth,
    tFifth,sFifth,rFifth,qFifth,fFourth,oldOne⟩

theorem same_original_c14_eight_old_zero_excluded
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
    (eight : ActualColumns ((u-17)-3) 3=8)
    (oldZero : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=0) :
    False := by
  have forward := (same_original_c14_eight_forward u J v w c held
    secondOne previous epsilonZero alphaFourteen rows columns zero eight).2.2.2
  dsimp only [C14EightForwardAt] at forward
  obtain ⟨_lambda,_rFourth,_rCut,_qCut,_tFifth,_sFifth,_rFifth,
    _qBound,_fFourth,oldOne⟩ := forward
  omega

end Direct196Nongrowth.ActualFourteenSixteenC14Ports
