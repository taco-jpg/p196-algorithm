import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeTerminalGuard

/-!
SOURCE_ONLY_UNCOMPILED.
Keep the SAME supplied count-one endpoint. In the P9/next-P0 arm, the
actual R reflected cut controls Q2/Q3 and the true delayed Q cells.
A joined fourth-cell consequence retains all other R/Q cut alternatives.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZero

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

open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeTerminalGuard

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

def FifteenNineZeroAt
    (W L : Nat) (P R Q B : Nat → Nat) : Prop :=
  let rho := carry R (W-4)
  let sigma := carry Q (W-4)
  let beta := carry B (L-4)
  let nextSum :=
    carry (nextColumns B L) 3+carry (nextColumns B L) (L-4)
  P 2=15 ∧ P 3=9 ∧ carry P (W-4)=0 ∧ carry P (W-3)=0 ∧
  R 2=10 ∧ R 3=9 ∧ carry P 3=1 ∧ carry R 3=1 ∧ carry Q 3=0 ∧
  rho≤1 ∧ sigma≤1 ∧ beta≤1 ∧ Q 2=rho ∧ carry R (W-3)=rho ∧
  carry Q (W-2)=0 ∧ extended Q W (W-2)=9 ∧
  B 2=10+rho ∧ carry B 3=1 ∧
  (rho=0 →
    Q 3=9 ∧ carry Q (W-3)=sigma ∧ B 3=9+sigma ∧ carry B 4=1 ∧
    (sigma=0 → beta=1 ∨ (beta=0 ∧ 1≤nextSum))) ∧
  (rho=1 →
    Q 3=0 ∧ carry Q (W-3)=0 ∧ B 3=1 ∧ carry B 4=0 ∧
    2*(1+beta)+nextSum≤5)

private theorem fifteen_nine_zero
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q 2)
    (pFifteen : P 2=15) (pNine : P 3=9)
    (pNextZero : carry P (W-4)=0) :
    FifteenNineZeroAt W L P R Q B := by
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
  have pcTwo := actual_flat_cell P W 2 (R 2) pAd twoW pFlat (mapP 2 twoW)
  have pcThree := actual_flat_cell P W 3 (R 3) pAd threeW pFlat
    (mapP 3 threeW)
  have rcTwo := actual_flat_cell R W 2 (Q 2) rAd twoW rFlat (mapR 2 twoW)
  have rcThree := actual_flat_cell R W 3 (Q 3) rAd threeW rFlat
    (mapR 3 threeW)
  have qcOne := actual_grow_cell Q W 1 (B 1) qAd (by omega)
    qGrowing (mapQ 1 (by omega))
  have qcTwo := actual_grow_cell Q W 2 (B 2) qAd twoW
    qGrowing (mapQ 2 (by omega))
  have qcThree := actual_grow_cell Q W 3 (B 3) qAd threeW
    qGrowing (mapQ 3 threeL)
  have pReverse := pcThree.reflected
  have pHighZero : carry P (W-3)=0 := by omega
  have eventIndex : W-1-2=W-3 := by omega
  rw [eventIndex] at rEquation qEquation
  have rTwo : R 2=10 := by omega
  have pOrdinary := pcTwo.ordinary
  have rOrdinary := rcTwo.ordinary
  have pOrdThree : carry P 3=1 := by omega
  have rOrdThree : carry R 3=1 := by omega
  have pEmission := pcThree.emitted
  have rNine : R 3=9 := by omega
  have rhoBound := rcThree.hiNextBound
  have rReverse := rcThree.reflected
  have rHigh : carry R (W-3)=carry R (W-4) := by omega
  have qTwo : Q 2=carry R (W-4) := by omega
  have qOrdinary := qcTwo.ordinary
  have qOrdThree : carry Q 3=0 := by omega
  have rEmission := rcThree.emitted
  have qThirdCases : Q 3=0 ∨ Q 3=9 := by omega
  have sigmaBound := qcThree.hiNextBound
  have qHiBound := qcThree.hiBound
  have qReverse := qcThree.reflected
  have qReverseTwo := qcTwo.reflected
  have qHiTwo : carry Q (W-2)=0 := by omega
  have qDelayTwo := qcOne.delayed
  have delayTwo : extended Q W (W-2)=9 := by omega
  have qDelayThree := qcTwo.delayed
  have qEmitTwo := qcTwo.emitted
  have qEmitThree := qcThree.emitted
  have bTwo : B 2=10+carry R (W-4) := by omega
  have bEquation :
      B 3=Q 3+carry R (W-4)+carry Q (W-3) := by
    rcases qThirdCases with zero | nine <;> omega
  have bBits := carry_bounded B L bAd.2.2.1
  have bLoTwoBound := bBits 2 (by omega)
  have betaBound := bBits (L-4) (by omega)
  have bOrdinaryTwo := (folded_carry_transition B L 2
    (by omega) bAd.2.2.2.1).1
  have bOrdinaryThree := (folded_carry_transition B L 3
    threeL bAd.2.2.2.1).1
  have bOrdThree : carry B 3=1 := by omega
  have bGuard := guard 3 threeL
  have bIndex : L-1-3=L-4 := by omega
  rw [bIndex] at bGuard
  refine ⟨pFifteen,pNine,pNextZero,pHighZero,rTwo,rNine,pOrdThree,rOrdThree,
    qOrdThree,rhoBound,sigmaBound,betaBound,qTwo,rHigh,qHiTwo,delayTwo,
    bTwo,bOrdThree,?_,?_⟩
  · intro rhoZero
    have qNine : Q 3=9 := by omega
    have qHigh : carry Q (W-3)=carry Q (W-4) := by omega
    have bThird : B 3=9+carry Q (W-4) := by omega
    have bOrdFour : carry B 4=1 := by omega
    refine ⟨qNine,qHigh,bThird,bOrdFour,?_⟩
    intro sigmaZero
    have bNine : B 3=9 := by omega
    have nineGuard := bGuard
    rw [bNine] at nineGuard
    have criterion := (double_guard_nine
      (carry B 3+carry B (L-4))
      (carry (nextColumns B L) 3+carry (nextColumns B L) (L-4))).mp nineGuard
    omega
  · intro rhoOne
    have qZero : Q 3=0 := by omega
    have qHighZero : carry Q (W-3)=0 := by omega
    have bOne : B 3=1 := by omega
    have bOrdFour : carry B 4=0 := by omega
    refine ⟨qZero,qHighZero,bOne,bOrdFour,?_⟩
    have oneGuard := bGuard
    rw [bOne] at oneGuard
    unfold DoubleLowGuard at oneGuard
    omega


def FifteenNineZeroFourthAt
    (K W L : Nat) (S P R Q B : Nat → Nat) : Prop :=
  S 4=0 ∧ P 4=1 ∧ R 4=3 ∧ Q 4=7 ∧ B 4=16 ∧
  carry S (K-4)=0 ∧ carry P (W-5)=0 ∧ carry R (W-5)=0 ∧
  carry B (L-4)=1 ∧ nextColumns B L 3=0 ∧
  carry S 5=0 ∧ carry P 5=0 ∧ carry R 5=0 ∧ carry Q 5=0 ∧
  carry B 5=1 ∧ carry S (K-5)≤1 ∧ carry Q (W-5)≤1 ∧
  carry B (L-5)≤1 ∧
  2*(1+carry B (L-5))+
    (carry (nextColumns B L) 4+carry (nextColumns B L) (L-5))≤5

private theorem fifteen_nine_zero_fourth
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q 2)
    (held : FifteenNineZeroAt W L P R Q B)
    (sSeventeen : S 2=17) (sThirdOne : S 3=1)
    (rhoZero : carry R (W-4)=0) (sigmaZero : carry Q (W-4)=0) :
    FifteenNineZeroFourthAt K W L S P R Q B := by
  obtain ⟨pFifteen,pNine,pNextZero,pHighZero,rTwo,rNine,pOrdThree,rOrdThree,
    qOrdThree,rhoBound,sigmaBound,betaBound,qTwo,rHigh,qHiTwo,delayTwo,
    bTwo,bOrdThree,zeroMode,oneMode⟩ := held
  obtain ⟨qNine,qHigh,bThird,bOrdFour,nineGuard⟩ := zeroMode rhoZero
  have bNine : B 3=9 := by omega
  have qHighZero : carry Q (W-3)=0 := by omega
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,guard,nonlow,cells⟩ := rows
  obtain ⟨lower,inside,gap,even,eventPrefix,sourcePrefix,pLoTwo,pHiTwo,
    rLoTwo,rHiTwo,qLoTwo,pLower,pUpper,rLower,qUpper,pInner,rInner,
    rEquation,qEquation,qNotThree,qNotEight,fifteenGuard,seventeenGuard⟩ :=
    interior
  have fourK : 4<K := by omega
  have fourW : 4<W := by omega
  have fourL : 4<L := by omega
  have scThree := actual_grow_cell S K 3 (P 3) sAd (by omega)
    sGrowing (mapS 3 (by omega))
  have scFour := actual_grow_cell S K 4 (P 4) sAd fourK
    sGrowing (mapS 4 fourW)
  have pcThree := actual_flat_cell P W 3 (R 3) pAd (by omega)
    pFlat (mapP 3 (by omega))
  have pcFour := actual_flat_cell P W 4 (R 4) pAd fourW
    pFlat (mapP 4 fourW)
  have rcThree := actual_flat_cell R W 3 (Q 3) rAd (by omega)
    rFlat (mapR 3 (by omega))
  have rcFour := actual_flat_cell R W 4 (Q 4) rAd fourW
    rFlat (mapR 4 fourW)
  have qcThree := actual_grow_cell Q W 3 (B 3) qAd (by omega)
    qGrowing (mapQ 3 (by omega))
  have qcFour := actual_grow_cell Q W 4 (B 4) qAd fourW
    qGrowing (mapQ 4 fourL)
  have bcThree := actual_flat_cell B L 3 (nextColumns B L 3) bAd
    (by omega) bFlat rfl
  have bcFour := actual_flat_cell B L 4 (nextColumns B L 4) bAd
    fourL bFlat rfl
  have pOrdinaryThree := pcThree.ordinary
  have rOrdinaryThree := rcThree.ordinary
  have qOrdinaryThree := qcThree.ordinary
  have pOrdFour : carry P 4=1 := by omega
  have rOrdFour : carry R 4=1 := by omega
  have qOrdFour : carry Q 4=0 := by omega
  have pNextBound := pcFour.hiNextBound
  have rNextBound := rcFour.hiNextBound
  have qNextBound := qcFour.hiNextBound
  have pReverseFour := pcFour.reflected
  have rReverseFour := rcFour.reflected
  have qReverseFour := qcFour.reflected
  have pSmall : P 4+carry P (W-5)≤9 := by omega
  have rSmall : R 4+carry R (W-5)≤9 := by omega
  have qSmall : Q 4+carry Q (W-5)≤9 := by omega
  have pEmission := pcFour.emitted
  have rEmission := rcFour.emitted
  have qDelay := qcThree.delayed
  have qDelayFour : extended Q W (W-4)=9 := by omega
  have qEmission := qcFour.emitted
  have bFourth : B 4=Q 4+9 := by omega
  have qPositive : 1≤Q 4 := by
    by_cases rNineFour : R 4=9
    · omega
    · omega
  have bGuard := guard 4 fourL
  have bIndex : L-1-4=L-5 := by omega
  rw [bIndex] at bGuard
  have bCases : B 4=10 ∨ B 4=11 ∨ B 4=14 ∨ B 4=15 ∨ B 4=16 := by
    unfold DoubleLowGuard at bGuard
    omega
  have qCases : Q 4=1 ∨ Q 4=2 ∨ Q 4=5 ∨ Q 4=6 ∨ Q 4=7 := by
    omega
  have rCases : R 4=0 ∨ R 4=2 ∨ R 4=3 := by
    rcases qCases with one | two | five | six | seven <;> omega
  have pCases : P 4=0 ∨ P 4=1 := by
    rcases rCases with zero | two | three <;> omega
  have sBits := carry_bounded S K sAd.2.2.1
  have sOrdTwoBound := sBits 2 (by omega)
  have sOrdinaryTwo := (folded_carry_transition S K 2
    (by omega) sAd.2.2.2.1).1
  have sOrdThree : carry S 3=1 := by omega
  have sOrdinaryThree := scThree.ordinary
  have sOrdFour : carry S 4=0 := by omega
  have sNextBound := scFour.hiNextBound
  have sInnerBound := scThree.hiNextBound
  have sDelay := scThree.delayed
  have sEmission := scFour.emitted
  have sReverseFour := scFour.reflected
  have pPositive : 1≤P 4 := by omega
  have pOneFour : P 4=1 := by omega
  have sInnerZero : carry S (K-4)=0 := by omega
  have sZeroFour : S 4=0 := by omega
  have rThreeFour : R 4=3 := by omega
  have pNextZeroFive : carry P (W-5)=0 := by omega
  have qSevenFour : Q 4=7 := by omega
  have rNextZeroFive : carry R (W-5)=0 := by omega
  have bSixteenFour : B 4=16 := by omega
  have bNextBound := bcFour.hiNextBound
  have bReverseFour := bcFour.reflected
  have bInnerOne : carry B (L-4)=1 := by omega
  have bThirdEmission := bcThree.emitted
  have bNextThirdZero : nextColumns B L 3=0 := by omega
  have sOrdinaryFour := scFour.ordinary
  have pOrdinaryFour := pcFour.ordinary
  have rOrdinaryFour := rcFour.ordinary
  have qOrdinaryFour := qcFour.ordinary
  have bOrdinaryFour := bcFour.ordinary
  have sOrdFive : carry S 5=0 := by omega
  have pOrdFive : carry P 5=0 := by omega
  have rOrdFive : carry R 5=0 := by omega
  have qOrdFive : carry Q 5=0 := by omega
  have bOrdFive : carry B 5=1 := by omega
  have sixteenGuard := bGuard
  rw [bSixteenFour] at sixteenGuard
  unfold DoubleLowGuard at sixteenGuard
  refine ⟨sZeroFour,pOneFour,rThreeFour,qSevenFour,bSixteenFour,sInnerZero,
    pNextZeroFive,rNextZeroFive,bInnerOne,bNextThirdZero,sOrdFive,pOrdFive,
    rOrdFive,qOrdFive,bOrdFive,sNextBound,qNextBound,bNextBound,?_⟩
  omega

def TenLowThreeNineZeroAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  TenLowThreeTerminalGuardAt a s r W L i Q B ∧
  ((ActualColumns a 3=8 ∨ ActualColumns a 3=17) →
    carry (ActualColumns (s+1)) (ActualWidth r-4)=1 →
    ActualColumns (r+1) 3=9 →
    carry (ActualColumns (r+1)) (W-4)=0 →
    FifteenNineZeroAt W L (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
    (carry (ActualColumns (r+2)) (W-4)=0 →
      carry Q (W-4)=0 →
      FifteenNineZeroFourthAt (ActualWidth r) W L (ActualColumns r)
        (ActualColumns (r+1)) (ActualColumns (r+2)) Q B))

theorem same_supplied_ten_low_three_nine_zero
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeTerminalGuardAt a s r W L i Q B) :
    TenLowThreeNineZeroAt a s r W L i Q B := by
  refine ⟨held,?_⟩
  intro alternatives vNext pNine pNextZero
  have residual := held.1
  have alias := residual.2.2.2.2 alternatives vNext
  obtain ⟨iTwo,vFour,vNextHeld,xNine,xNext,xHigh,yZero,yHigh,
    yEighteen,sSeventeen,pFifteen,yNextBound,sSmall,sHigh,
    pThird,pModes,fifteen⟩ := alias
  have rows := residual.1.1.2.1
  have interior := residual.1.1.2.2.1
  rw [iTwo] at interior
  have correlated := fifteen_nine_zero (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
    Q B rows interior pFifteen pNine pNextZero
  refine ⟨correlated,?_⟩
  intro rhoZero sigmaZero
  have sThirdOne : ActualColumns r 3=1 := by omega
  exact fifteen_nine_zero_fourth (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
    Q B rows interior correlated sSeventeen sThirdOne rhoZero sigmaZero

def CountOneTenLowThreeNineZeroData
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
            TenLowThreeNineZeroAt a s r W L i (columnSum g W) (columnSum e L)))


theorem refine_supplied_count_one_ten_low_three_nine_zero
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeTerminalGuardData t L W d e g) :
    CountOneTenLowThreeTerminalGuardData t L W d e g ∧
      CountOneTenLowThreeNineZeroData t L W d e g := by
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
  exact same_supplied_ten_low_three_nine_zero a s r W L i
    (columnSum g W) (columnSum e L) (endpoint third)

theorem refine_supplied_c12_ten_low_three_nine_zero
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeTerminalGuardData t L W d e g ∧
      CountOneTenLowThreeNineZeroData t L W d e g := by
  have prior := refine_supplied_c12_ten_low_three_terminal_guard
    t L W d e g held
  have refined := refine_supplied_count_one_ten_low_three_nine_zero
    t L W d e g prior.2.2.2.2
  exact ⟨held,prior.2.1,prior.2.2.1,prior.2.2.2.1,refined.1,refined.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZero
