import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual
import P196.Direct196Nongrowth.Double

/-!
SOURCE_ONLY_UNCOMPILED.
Consume the original SAME P/R/Q/B endpoint, including its full DoubleLowGuard.
The P9/high-reflected alias forces the next R reflected cut to one.
The P10 alternative forces the next P reflected cut to zero.
Other P9 inlets and all unrelated low3 modes remain.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeTerminalGuard

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open P196.Research.Actual196OuterTenReturnThirdColumns
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNine
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshPredecessor
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshTwoPrior
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Actual196OneGrowthFirstHitSeventeenRestriction
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEndpoint
open NormalizationBridge
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeAlias
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSmallEndpoint

open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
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

def FifteenOneHighGuardAt
    (W : Nat) (P R Q B : Nat → Nat) : Prop :=
  P 2=15 ∧ carry P (W-3)=1 ∧ carry R (W-3)=0 ∧
  R 2=11 ∧ Q 2=2 ∧ B 2=12 ∧ carry B 3=1 ∧
  carry P 3=1 ∧ carry R 3=1 ∧ carry Q 3=0 ∧
  carry Q (W-3)=0 ∧
  carry P (W-4)≤1 ∧ carry R (W-4)≤1 ∧
  (P 3=9 →
    carry P (W-4)=1 ∧ carry R (W-4)=1 ∧
    R 3=0 ∧ Q 3=2 ∧ B 3=4) ∧
  (P 3=10 →
    carry P (W-4)=0 ∧ R 3=1 ∧
    Q 3=3+carry R (W-4) ∧ B 3=5+carry R (W-4))

private theorem fifteen_one_high_guard
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q 2)
    (pFifteen : P 2=15) (pHigh : carry P (W-3)=1)
    (pModes : P 3=9 ∨ P 3=10) :
    FifteenOneHighGuardAt W P R Q B := by
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,guard,nonlow,cells⟩ := rows
  obtain ⟨lower,inside,gap,even,eventPrefix,sourcePrefix,pLoTwo,pHiTwo,
    rLoTwo,rHiTwo,qLoTwo,pLower,pUpper,rLower,qUpper,pInner,rInner,
    rEquation,qEquation,qNotThree,qNotEight,fifteenGuard,seventeenGuard⟩ :=
    interior
  have twoW : 2<W := by omega
  have threeW : 3<W := by omega
  have threeL : 3<L := by omega
  have eventIndex : W-1-2=W-3 := by omega
  have fifteen := fifteenGuard pFifteen
  rw [eventIndex] at rEquation qEquation fifteen
  have rHigh : carry R (W-3)=0 := by omega
  have rTwo : R 2=11 := by omega
  have qTwo : Q 2=2 := by omega
  have pcTwo := actual_flat_cell P W 2 (R 2) pAd twoW pFlat
    (mapP 2 twoW)
  have pcThree := actual_flat_cell P W 3 (R 3) pAd threeW pFlat
    (mapP 3 threeW)
  have rcTwo := actual_flat_cell R W 2 (Q 2) rAd twoW rFlat
    (mapR 2 twoW)
  have rcThree := actual_flat_cell R W 3 (Q 3) rAd threeW rFlat
    (mapR 3 threeW)
  have qcOne := actual_grow_cell Q W 1 (B 1) qAd (by omega)
    qGrowing (mapQ 1 (by omega))
  have qcTwo := actual_grow_cell Q W 2 (B 2) qAd twoW
    qGrowing (mapQ 2 (by omega))
  have qcThree := actual_grow_cell Q W 3 (B 3) qAd threeW
    qGrowing (mapQ 3 threeL)
  have pOrdinaryTwo := pcTwo.ordinary
  have rOrdinaryTwo := rcTwo.ordinary
  have qOrdinaryTwo := qcTwo.ordinary
  have pOrdThree : carry P 3=1 := by omega
  have rOrdThree : carry R 3=1 := by omega
  have qOrdThree : carry Q 3=0 := by omega
  have pNextBound := pcThree.hiNextBound
  have rNextBound := rcThree.hiNextBound
  have qNextBound := qcThree.hiNextBound
  have pReverse := pcThree.reflected
  have pEmission := pcThree.emitted
  have rEmission := rcThree.emitted
  have qReverse := qcThree.reflected
  rw [pHigh] at pReverse
  rw [pOrdThree] at pEmission
  rw [rOrdThree] at rEmission
  have rSmall : R 3≤2 := by
    rcases pModes with nine | ten
    · omega
    · omega
  have qSmall : Q 3≤6 := by omega
  have qHighThree : carry Q (W-3)=0 := by omega
  have qReverseTwo := qcTwo.reflected
  have qHighTwo : carry Q (W-2)=0 := by omega
  have qDelayTwo := qcOne.delayed
  have qDelayThree := qcTwo.delayed
  have delayTwo : extended Q W (W-2)=9 := by omega
  have delayThree : extended Q W (W-3)=2 := by omega
  have qEmitTwo := qcTwo.emitted
  have qEmitThree := qcThree.emitted
  have bTwo : B 2=12 := by omega
  have bThree : B 3=Q 3+2 := by omega
  have bLowBound := carry_bounded B L bAd.2.2.1 2 (by omega)
  have bOrdinaryTwo := (folded_carry_transition B L 2
    (by omega) bAd.2.2.2.1).1
  have bOrdThree : carry B 3=1 := by omega
  have bGuard := guard 3 threeL
  have bNotThree := double_guard_excludes_three (B 3)
    (carry B 3+carry B (L-1-3))
    (carry (nextColumns B L) 3+carry (nextColumns B L) (L-1-3))
    bGuard
  have bNotSeven : B 3≠7 := by
    intro seven
    have sevenGuard := bGuard
    rw [seven] at sevenGuard
    unfold DoubleLowGuard at sevenGuard
    omega
  refine ⟨pFifteen,pHigh,rHigh,rTwo,qTwo,bTwo,bOrdThree,
    pOrdThree,rOrdThree,qOrdThree,qHighThree,pNextBound,rNextBound,?_,?_⟩
  · intro nine
    have pNext : carry P (W-4)=1 := by omega
    have rZero : R 3=0 := by omega
    have qThird : Q 3=1+carry R (W-4) := by omega
    have rNext : carry R (W-4)=1 := by omega
    exact ⟨pNext,rNext,rZero,by omega,by omega⟩
  · intro ten
    have rThird : R 3=1+carry P (W-4) := by omega
    have qThird : Q 3=3+2*carry P (W-4)+carry R (W-4) := by omega
    have pNext : carry P (W-4)=0 := by
      apply Classical.byContradiction
      intro different
      have one : carry P (W-4)=1 := by omega
      have bLower : 7≤B 3 := by omega
      have bUpper : B 3≤8 := by omega
      omega
    exact ⟨pNext,by omega,by omega,by omega⟩

def TenLowThreeTerminalGuardAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  TenLowThreeResidualAt a s r W L i Q B ∧
  ((ActualColumns a 3=8 ∨ ActualColumns a 3=17) →
    carry (ActualColumns (s+1)) (ActualWidth r-4)=1 →
    (ActualColumns (r+1) 3=9 →
      carry (ActualColumns (r+1)) (W-4)=1 →
      FifteenOneHighGuardAt W (ActualColumns (r+1))
        (ActualColumns (r+2)) Q B) ∧
    (ActualColumns (r+1) 3=10 →
      FifteenOneHighGuardAt W (ActualColumns (r+1))
        (ActualColumns (r+2)) Q B))

theorem same_supplied_ten_low_three_terminal_guard
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeResidualAt a s r W L i Q B) :
    TenLowThreeTerminalGuardAt a s r W L i Q B := by
  refine ⟨held,?_⟩
  intro alternatives vNext
  have alias := held.2.2.2.2 alternatives vNext
  obtain ⟨iTwo,vFour,vNextHeld,xNine,xNext,xHigh,yZero,yHigh,
    yEighteen,sSeventeen,pFifteen,yNextBound,sSmall,sHigh,
    pThird,pModes,fifteen⟩ := alias
  have rows := held.1.1.2.1
  have interior := held.1.1.2.2.1
  rw [iTwo] at interior
  have pAd := rows.2.1
  have widthRoom := interior.2.2.1
  have room : 3<W := by omega
  have pBits := carry_bounded (ActualColumns (r+1)) W pAd.2.2.1
  have pNextBound := pBits (W-4) (by omega)
  have pReverse := (folded_carry_transition (ActualColumns (r+1))
    W 3 room pAd.2.2.2.1).2
  have reflectedIndex : W-1-3=W-4 := by omega
  rw [reflectedIndex] at pReverse
  constructor
  · intro nine nextOne
    have pHigh : carry (ActualColumns (r+1)) (W-3)=1 := by omega
    exact fifteen_one_high_guard (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      Q B rows interior pFifteen pHigh pModes
  · intro ten
    have pHigh : carry (ActualColumns (r+1)) (W-3)=1 := by omega
    exact fifteen_one_high_guard (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      Q B rows interior pFifteen pHigh pModes

def CountOneTenLowThreeTerminalGuardData
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  ∃ r count : Nat,
    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit) ∧
          (ActualColumns a 2=3 →
            TenLowThreeTerminalGuardAt a s r W L i (columnSum g W) (columnSum e L)))

theorem refine_supplied_count_one_ten_low_three_terminal_guard
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeResidualData t L W d e g) :
    CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeTerminalGuardData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four,two⟩ := enriched one
  refine ⟨i,event,fourteen,ten,four,?_⟩
  intro s entry atTwo
  obtain ⟨columns,past,fresh⟩ := two s entry atTwo
  refine ⟨columns,past,?_⟩
  intro a origin
  obtain ⟨nine,previous,twoPrior,growing,low,endpoint⟩ := fresh a origin
  refine ⟨nine,previous,twoPrior,growing,low,?_⟩
  intro third
  exact same_supplied_ten_low_three_terminal_guard a s r W L i
    (columnSum g W) (columnSum e L) (endpoint third)

theorem refine_supplied_c12_ten_low_three_terminal_guard
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeTerminalGuardData t L W d e g := by
  have prior := refine_supplied_c12_ten_low_three_residual
    t L W d e g held
  have refined := refine_supplied_count_one_ten_low_three_terminal_guard
    t L W d e g prior.2.2.2
  exact ⟨held,prior.2.1,prior.2.2.1,refined.1,refined.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeTerminalGuard
