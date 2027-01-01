import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeZeroOutlet

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME supplied low3 history gives a uniform necessary cut transition
for D,C,B,A,U,V,X,Y,S. Both growing delay digits and every row's own
width are retained. The fixed projected path below is not a row,
an actual orbit segment, or a finite-width realization.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeCutDynamics

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open NormalizationBridge
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeAlias
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeOutlet
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeZeroOutlet
open Actual196OneGrowthFirstHitSeventeenRestriction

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

private theorem actual_extended_bound
    (q : Nat → Nat) (L j : Nat) (ad : Admissible L q) :
    extended q L j ≤ 9 := by
  unfold extended
  split
  · exact output_bounded q j
  · have bit := carry_bounded q L ad.2.2.1 L (Nat.le_refl L)
    omega

structure LowThreeCutState where
  dLo : Nat
  cLo : Nat
  bLo : Nat
  aLo : Nat
  uLo : Nat
  vLo : Nat
  xLo : Nat
  yLo : Nat
  sLo : Nat
  dHi : Nat
  cHi : Nat
  bHi : Nat
  aHi : Nat
  uHi : Nat
  vHi : Nat
  xHi : Nat
  yHi : Nat
  sHi : Nat
  aDelay : Nat
  uDelay : Nat

structure LowThreeColumns where
  d : Nat
  c : Nat
  b : Nat
  a : Nat
  u : Nat
  v : Nat
  x : Nat
  y : Nat
  s : Nat

structure LowThreeCutBounds (z : LowThreeCutState) : Prop where
  dLoBound : z.dLo ≤ 1
  cLoBound : z.cLo ≤ 1
  bLoBound : z.bLo ≤ 1
  aLoBound : z.aLo ≤ 1
  uLoBound : z.uLo ≤ 1
  vLoBound : z.vLo ≤ 1
  xLoBound : z.xLo ≤ 1
  yLoBound : z.yLo ≤ 1
  sLoBound : z.sLo ≤ 1
  dHiBound : z.dHi ≤ 1
  cHiBound : z.cHi ≤ 1
  bHiBound : z.bHi ≤ 1
  aHiBound : z.aHi ≤ 1
  uHiBound : z.uHi ≤ 1
  vHiBound : z.vHi ≤ 1
  xHiBound : z.xHi ≤ 1
  yHiBound : z.yHi ≤ 1
  sHiBound : z.sHi ≤ 1
  aDelayBound : z.aDelay ≤ 9
  uDelayBound : z.uDelay ≤ 9

structure LowThreeColumnStep
    (q : LowThreeColumns) (left right : LowThreeCutState) : Prop where
  beforeBounds : LowThreeCutBounds left
  afterBounds : LowThreeCutBounds right
  dBound : q.d ≤ 18
  cBound : q.c ≤ 18
  bBound : q.b ≤ 18
  aBound : q.a ≤ 18
  uBound : q.u ≤ 18
  vBound : q.v ≤ 18
  xBound : q.x ≤ 18
  yBound : q.y ≤ 18
  sBound : q.s ≤ 18
  dOrd : right.dLo = (q.d+left.dLo)/10
  cOrd : right.cLo = (q.c+left.cLo)/10
  bOrd : right.bLo = (q.b+left.bLo)/10
  aOrd : right.aLo = (q.a+left.aLo)/10
  uOrd : right.uLo = (q.u+left.uLo)/10
  vOrd : right.vLo = (q.v+left.vLo)/10
  xOrd : right.xLo = (q.x+left.xLo)/10
  yOrd : right.yLo = (q.y+left.yLo)/10
  sOrd : right.sLo = (q.s+left.sLo)/10
  dRef : left.dHi = (q.d+right.dHi)/10
  cRef : left.cHi = (q.c+right.cHi)/10
  bRef : left.bHi = (q.b+right.bHi)/10
  aRef : left.aHi = (q.a+right.aHi)/10
  uRef : left.uHi = (q.u+right.uHi)/10
  vRef : left.vHi = (q.v+right.vHi)/10
  xRef : left.xHi = (q.x+right.xHi)/10
  yRef : left.yHi = (q.y+right.yHi)/10
  sRef : left.sHi = (q.s+right.sHi)/10
  dc : q.c = (q.d+left.dLo)%10+(q.d+right.dHi)%10
  cb : q.b = (q.c+left.cLo)%10+(q.c+right.cHi)%10
  ba : q.a = (q.b+left.bLo)%10+(q.b+right.bHi)%10
  au : q.u = (q.a+left.aLo)%10+left.aDelay
  uv : q.v = (q.u+left.uLo)%10+left.uDelay
  vx : q.x = (q.v+left.vLo)%10+(q.v+right.vHi)%10
  xy : q.y = (q.x+left.xLo)%10+(q.x+right.xHi)%10
  ys : q.s = (q.y+left.yLo)%10+(q.y+right.yHi)%10
  aDelay : right.aDelay = (q.a+right.aHi)%10
  uDelay : right.uDelay = (q.u+right.uHi)%10

def LowThreeCutStep (left right : LowThreeCutState) : Prop :=
  ∃ q, LowThreeColumnStep q left right

def actualLowThreeCutState (a s r j : Nat) : LowThreeCutState where
  dLo := carry (ActualColumns (a-3)) j
  cLo := carry (ActualColumns (a-2)) j
  bLo := carry (ActualColumns (a-1)) j
  aLo := carry (ActualColumns (a)) j
  uLo := carry (ActualColumns (s)) j
  vLo := carry (ActualColumns (s+1)) j
  xLo := carry (ActualColumns (s+2)) j
  yLo := carry (ActualColumns (s+3)) j
  sLo := carry (ActualColumns (r)) j
  dHi := carry (ActualColumns (a-3)) (ActualWidth a-j)
  cHi := carry (ActualColumns (a-2)) (ActualWidth a-j)
  bHi := carry (ActualColumns (a-1)) (ActualWidth a-j)
  aHi := carry (ActualColumns (a)) (ActualWidth a-j)
  uHi := carry (ActualColumns (s)) (ActualWidth s-j)
  vHi := carry (ActualColumns (s+1)) (ActualWidth r-j)
  xHi := carry (ActualColumns (s+2)) (ActualWidth r-j)
  yHi := carry (ActualColumns (s+3)) (ActualWidth r-j)
  sHi := carry (ActualColumns (r)) (ActualWidth r-j)
  aDelay := extended (ActualColumns a) (ActualWidth a) (ActualWidth a-j)
  uDelay := extended (ActualColumns s) (ActualWidth s) (ActualWidth s-j)

def actualLowThreeColumns (a s r j : Nat) : LowThreeColumns where
  d := ActualColumns (a-3) j
  c := ActualColumns (a-2) j
  b := ActualColumns (a-1) j
  a := ActualColumns (a) j
  u := ActualColumns (s) j
  v := ActualColumns (s+1) j
  x := ActualColumns (s+2) j
  y := ActualColumns (s+3) j
  s := ActualColumns (r) j

def LowThreeCenterAt (L j q lo hi loNext hiNext : Nat) : Prop :=
  (L=2*j → lo=hi) ∧
  (L=2*j+1 → q%2=0 ∧ hi=loNext ∧ hiNext=lo)

def LowThreeDelayCenterAt (L j q lo delay delayNext : Nat) : Prop :=
  (L=2*j → delay=(q+lo)%10) ∧
  (L=2*j+1 → delayNext=(q+lo)%10)

private theorem actual_center_cut
    (q : Nat → Nat) (L j : Nat) (ad : Admissible L q) (room : j<L) :
    LowThreeCenterAt L j (q j) (carry q j) (carry q (L-j))
      (carry q (j+1)) (carry q (L-(j+1))) := by
  constructor
  · intro even
    have index : L-j=j := by omega
    rw [index]
  · intro odd
    have parity : q j%2=0 := ad.2.2.2.2 j room (by omega)
    have indexLeft : L-j=j+1 := by omega
    have indexRight : L-(j+1)=j := by omega
    exact ⟨parity,congrArg (carry q) indexLeft,
      congrArg (carry q) indexRight⟩

private theorem actual_center_delay
    (q : Nat → Nat) (L j : Nat) (room : j<L) :
    LowThreeDelayCenterAt L j (q j) (carry q j)
      (extended q L (L-j)) (extended q L (L-(j+1))) := by
  constructor
  · intro even
    have index : L-j=j := by omega
    simp only [index,extended,room,if_true,output]
  · intro odd
    have index : L-(j+1)=j := by omega
    simp only [index,extended,room,if_true,output]

def LowThreeCenters (q : LowThreeColumns)
    (left right : LowThreeCutState) (M j : Nat) : Prop :=
  LowThreeCenterAt M j q.d left.dLo left.dHi right.dLo right.dHi ∧
  LowThreeCenterAt M j q.c left.cLo left.cHi right.cLo right.cHi ∧
  LowThreeCenterAt M j q.b left.bLo left.bHi right.bLo right.bHi ∧
  LowThreeCenterAt M j q.a left.aLo left.aHi right.aLo right.aHi ∧
  LowThreeCenterAt (M+1) j q.u left.uLo left.uHi right.uLo right.uHi ∧
  LowThreeCenterAt (M+2) j q.v left.vLo left.vHi right.vLo right.vHi ∧
  LowThreeCenterAt (M+2) j q.x left.xLo left.xHi right.xLo right.xHi ∧
  LowThreeCenterAt (M+2) j q.y left.yLo left.yHi right.yLo right.yHi ∧
  LowThreeCenterAt (M+2) j q.s left.sLo left.sHi right.sLo right.sHi ∧
  LowThreeDelayCenterAt M j q.a left.aLo left.aDelay right.aDelay ∧
  LowThreeDelayCenterAt (M+1) j q.u left.uLo left.uDelay right.uDelay

def LowThreeTerminalCuts
    (atM atN atK : LowThreeCutState) : Prop :=
  atM.dLo=0 ∧ atM.dHi=0 ∧ atM.cLo=0 ∧ atM.cHi=0 ∧
  atM.bLo=0 ∧ atM.bHi=0 ∧ atM.aLo=1 ∧ atM.aHi=0 ∧
  atM.aDelay=9 ∧ atN.uLo=1 ∧ atN.uHi=0 ∧ atN.uDelay=0 ∧
  atK.vLo=0 ∧ atK.vHi=0 ∧ atK.xLo=0 ∧ atK.xHi=0 ∧
  atK.yLo=0 ∧ atK.yHi=0 ∧ atK.sLo=1 ∧ atK.sHi=0

def TenLowThreeCutDynamicsAt (a s r : Nat) : Prop :=
  (∀ j, j<ActualWidth a →
    LowThreeColumnStep (actualLowThreeColumns a s r j)
      (actualLowThreeCutState a s r j) (actualLowThreeCutState a s r (j+1)) ∧
    LowThreeCenters (actualLowThreeColumns a s r j)
      (actualLowThreeCutState a s r j) (actualLowThreeCutState a s r (j+1))
      (ActualWidth a) j) ∧
  LowThreeTerminalCuts
    (actualLowThreeCutState a s r (ActualWidth a))
    (actualLowThreeCutState a s r (ActualWidth s))
    (actualLowThreeCutState a s r (ActualWidth r))

def lowThreeFourthState (sigma : Nat) : LowThreeCutState where
  dLo := 1
  cLo := 1
  bLo := 0
  aLo := 1
  uLo := 1
  vLo := 0
  xLo := 0
  yLo := 1
  sLo := 0
  dHi := 0
  cHi := 1
  bHi := 0
  aHi := 0
  uHi := 1
  vHi := 0
  xHi := 0
  yHi := 1
  sHi := sigma
  aDelay := 5
  uDelay := 0

def TenLowThreeFourthCutEntryAt (a s r : Nat) : Prop :=
  ActualColumns a 3=15 →
  ActualColumns (a-3) 4=5 →
  carry (ActualColumns (a-2)) (ActualWidth a-5)=0 →
  carry (ActualColumns (a-1)) (ActualWidth a-5)=0 →
  ActualColumns (s+2) 4≤7 ∧ ActualColumns (s+3) 3=9 ∧
  ActualColumns r 3=0 ∧
  carry (ActualColumns r) (ActualWidth r-4)≤1 ∧
  actualLowThreeCutState a s r 4 =
    lowThreeFourthState (carry (ActualColumns r) (ActualWidth r-4))

theorem same_ten_low_three_cut_dynamics
    (a s r W : Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1) :
    ((((TenFreshNineFourthAt a s r W ∧
      TenFreshLowHistoryAt a s r W 1 ∧ TenFreshLowFourthCutsAt a 1) ∧
    ActualColumns (s+1) 2=9 ∧ 2≤ActualColumns (s+1) 3 ∧
    ((ActualColumns a 3=6 ∨ ActualColumns a 3=15) →
      ActualColumns s 3=9 ∧
      carry (ActualColumns s) (ActualWidth s-3)=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      ActualColumns (s+1) 3=2)) ∧
    (ActualColumns a 3=15 →
      ActualColumns (a-3) 4=5 →
      carry (ActualColumns (a-3)) (ActualWidth a-5)=0)) ∧
    (ActualColumns a 3=15 →
      ActualColumns (a-3) 4=5 →
      TenLowThreeZeroOutletAt a s r)) ∧
    TenLowThreeCutDynamicsAt a s r ∧ TenLowThreeFourthCutEntryAt a s r := by
  have retained := same_ten_low_three_zero_outlet a s r W fresh low
  have actualHistory := fresh.2.1.1
  have entry := fresh.2.1.2.1
  have columns := fresh.2.1.2.2.1
  have nine := fresh.1.1.1.1
  obtain ⟨held,past,clock,bitBound,currentThird,
    d,e,f,h,history,current,firstStep,secondStep,thirdStep⟩ := low
  obtain ⟨asTime,aWidths,aInitialRoom,aHead,aGrowth,aSecond,aLowOne,aLowTwo,
    aHighOne,aBetaTwo,aBetaThree,aLink,aDelayTwo,aAffine,aAlternatives,
    aNonNine,sSecond,sLowTwo,sHighOne,sThird,sLowThree,sRefTwo,nextShift,
    aReflected,aOrdinary,aDelayed,oneEmitted,twoEmitted⟩ := nine
  obtain ⟨route,vSecond,vInner,xSecondEntry,xInnerEntry,ySecond,yInnerEntry,
    sourceCases⟩ := entry
  obtain ⟨time,uHead,vHead,xHead,yHead,sHead,uGrowing,vFlat,xFlat,yFlat,
    vOuter,xOuter,yOuter,entryWidth⟩ := route
  let M := ActualWidth a
  let N := ActualWidth s
  let K := ActualWidth r
  let D := ActualColumns (a-3)
  let C := ActualColumns (a-2)
  let B := ActualColumns (a-1)
  let A := ActualColumns a
  let U := ActualColumns s
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let S := ActualColumns r
  have aTime : a+1=s := by omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have rTime : (s+3)+1=r := by omega
  have nWidth : N=M+1 := aWidths
  have kWidth : K=M+2 := by
    change K=N+1 at entryWidth
    omega
  have bWidth : ActualWidth (a-1)=M := firstStep.2.1.2.1.symm
  have cWidth : ActualWidth (a-2)=M := secondStep.2.1.2.1.symm
  have dWidth : ActualWidth (a-3)=M := thirdStep.2.1.2.1.symm
  have dAd := actualHistory.2.1 (a-3) (by omega)
  have cAd := actualHistory.2.1 (a-2) (by omega)
  have bAd := actualHistory.2.1 (a-1) (by omega)
  have aAd := actualHistory.2.1 a (by omega)
  have uAd := actualHistory.2.1 s (by omega)
  have vAd := actualHistory.2.1 (s+1) (by omega)
  have xAd := actualHistory.2.1 (s+2) (by omega)
  have yAd := actualHistory.2.1 (s+3) (by omega)
  have sAd := actualHistory.2.1 r (Nat.le_refl r)
  rw [dWidth] at dAd
  rw [cWidth] at cAd
  rw [bWidth] at bAd
  have dMode := thirdStep.2.2.2.1
  have cMode := secondStep.2.2.2.1
  have bMode := firstStep.2.2.2.1
  change carry D (ActualWidth (a-3))=0 at dMode
  change carry C (ActualWidth (a-2))=0 at cMode
  change carry B (ActualWidth (a-1))=0 at bMode
  rw [dWidth] at dMode
  rw [cWidth] at cMode
  rw [bWidth] at bMode
  change carry A M=1 at aGrowth
  change carry U N=1 at uGrowing
  change carry V (ActualWidth (s+1))=0 at vFlat
  change carry X (ActualWidth (s+2))=0 at xFlat
  change carry Y (ActualWidth (s+3))=0 at yFlat
  have aMapActual := actualHistory.2.2.1 a (by omega)
  have uMapActual := actualHistory.2.2.1 s (by omega)
  have vMapActual := actualHistory.2.2.1 (s+1) (by omega)
  have xMapActual := actualHistory.2.2.1 (s+2) (by omega)
  have yMapActual := actualHistory.2.2.1 (s+3) (by omega)
  have vWidth : ActualWidth (s+1)=K := by
    have step := uMapActual.1
    rw [nextWidth,uGrowing] at step
    simp only [Nat.one_ne_zero,if_false] at step
    omega
  have xWidth : ActualWidth (s+2)=K := by
    have step := vMapActual.1
    rw [xTime,nextWidth,vFlat] at step
    simp only [if_true] at step
    omega
  have yWidth : ActualWidth (s+3)=K := by
    have step := xMapActual.1
    rw [yTime,nextWidth,xFlat] at step
    simp only [if_true] at step
    omega
  rw [vWidth] at vAd vFlat
  rw [xWidth] at xAd xFlat
  rw [yWidth] at yAd yFlat
  change A 0=9 at aHead
  change U 0=10 at uHead
  change S 0=11 at sHead
  have sEndBit := carry_bounded S K sAd.2.2.1 (K-1) (by omega)
  have sEndEquation := (folded_carry_transition S K 0 sAd.1 sAd.2.2.2.1).2
  simp only [Nat.sub_zero] at sEndEquation
  have sGrowing : carry S K=1 := by omega

  -- Every target-domain bound is supplied separately from its actual width.
  have transitions : ∀ j,j<M →
      LowThreeColumnStep (actualLowThreeColumns a s r j)
        (actualLowThreeCutState a s r j) (actualLowThreeCutState a s r (j+1)) ∧
      LowThreeCenters (actualLowThreeColumns a s r j)
        (actualLowThreeCutState a s r j) (actualLowThreeCutState a s r (j+1))
        M j := by
    intro j roomM
    have roomN : j<N := by omega
    have roomK : j<K := by omega
    have dcMap : nextColumns D M j=C j := by
      have step := thirdStep.2.2.2.2.2 j (by rw [cWidth]; exact roomM)
      rw [dWidth] at step
      exact step
    have cbMap : nextColumns C M j=B j := by
      have step := secondStep.2.2.2.2.2 j (by rw [bWidth]; exact roomM)
      rw [cWidth] at step
      exact step
    have baMap : nextColumns B M j=A j := by
      have step := firstStep.2.2.2.2.2 j roomM
      rw [bWidth] at step
      exact step
    have auMap : nextColumns A M j=U j := by
      have step := aMapActual.2 j (by rw [aTime]; exact roomN)
      rw [aTime] at step
      exact step.symm
    have uvMap : nextColumns U N j=V j := by
      have step := uMapActual.2 j (by rw [vWidth]; exact roomK)
      exact step.symm
    have vxMap : nextColumns V K j=X j := by
      have step := vMapActual.2 j (by rw [xTime,xWidth]; exact roomK)
      rw [xTime,vWidth] at step
      exact step.symm
    have xyMap : nextColumns X K j=Y j := by
      have step := xMapActual.2 j (by rw [yTime,yWidth]; exact roomK)
      rw [yTime,xWidth] at step
      exact step.symm
    have ysMap : nextColumns Y K j=S j := by
      have step := yMapActual.2 j (by rw [rTime]; exact roomK)
      rw [rTime,yWidth] at step
      exact step.symm
    have dc := actual_flat_cell D M j (C j) dAd roomM dMode dcMap
    have cc := actual_flat_cell C M j (B j) cAd roomM cMode cbMap
    have bc := actual_flat_cell B M j (A j) bAd roomM bMode baMap
    have ac := actual_grow_cell A M j (U j) aAd roomM aGrowth auMap
    have uc := actual_grow_cell U N j (V j) uAd roomN uGrowing uvMap
    have vc := actual_flat_cell V K j (X j) vAd roomK vFlat vxMap
    have xc := actual_flat_cell X K j (Y j) xAd roomK xFlat xyMap
    have yc := actual_flat_cell Y K j (S j) yAd roomK yFlat ysMap
    have sBits := carry_bounded S K sAd.2.2.1
    have sCuts := folded_carry_transition S K j roomK sAd.2.2.2.1
    have sIndex : K-1-j=K-(j+1) := by omega
    rw [sIndex] at sCuts
    have before : LowThreeCutBounds (actualLowThreeCutState a s r j) :=
      ⟨dc.loBound,cc.loBound,bc.loBound,ac.loBound,uc.loBound,
        vc.loBound,xc.loBound,yc.loBound,sBits j (by omega),
        dc.hiBound,cc.hiBound,bc.hiBound,ac.hiBound,uc.hiBound,
        vc.hiBound,xc.hiBound,yc.hiBound,sBits (K-j) (by omega),
        actual_extended_bound A M (M-j) aAd,
        actual_extended_bound U N (N-j) uAd⟩
    have after : LowThreeCutBounds (actualLowThreeCutState a s r (j+1)) :=
      ⟨dc.loNextBound,cc.loNextBound,bc.loNextBound,ac.loNextBound,uc.loNextBound,
        vc.loNextBound,xc.loNextBound,yc.loNextBound,sBits (j+1) (by omega),
        dc.hiNextBound,cc.hiNextBound,bc.hiNextBound,ac.hiNextBound,uc.hiNextBound,
        vc.hiNextBound,xc.hiNextBound,yc.hiNextBound,sBits (K-(j+1)) (by omega),
        actual_extended_bound A M (M-(j+1)) aAd,
        actual_extended_bound U N (N-(j+1)) uAd⟩
    have step : LowThreeColumnStep (actualLowThreeColumns a s r j)
        (actualLowThreeCutState a s r j) (actualLowThreeCutState a s r (j+1)) :=
      { beforeBounds := before
        afterBounds := after
        dBound := dc.aBound
        cBound := cc.aBound
        bBound := bc.aBound
        aBound := ac.aBound
        uBound := uc.aBound
        vBound := vc.aBound
        xBound := xc.aBound
        yBound := yc.aBound
        sBound := sAd.2.2.1 j roomK
        dOrd := dc.ordinary
        cOrd := cc.ordinary
        bOrd := bc.ordinary
        aOrd := ac.ordinary
        uOrd := uc.ordinary
        vOrd := vc.ordinary
        xOrd := xc.ordinary
        yOrd := yc.ordinary
        sOrd := sCuts.1
        dRef := dc.reflected
        cRef := cc.reflected
        bRef := bc.reflected
        aRef := ac.reflected
        uRef := uc.reflected
        vRef := vc.reflected
        xRef := xc.reflected
        yRef := yc.reflected
        sRef := sCuts.2
        dc := dc.emitted
        cb := cc.emitted
        ba := bc.emitted
        au := ac.emitted
        uv := uc.emitted
        vx := vc.emitted
        xy := xc.emitted
        ys := yc.emitted
        aDelay := ac.delayed
        uDelay := uc.delayed }
    have centers :
      LowThreeCenterAt M j (D j) (carry D j) (carry D (M-j))
        (carry D (j+1)) (carry D (M-(j+1))) ∧
      LowThreeCenterAt M j (C j) (carry C j) (carry C (M-j))
        (carry C (j+1)) (carry C (M-(j+1))) ∧
      LowThreeCenterAt M j (B j) (carry B j) (carry B (M-j))
        (carry B (j+1)) (carry B (M-(j+1))) ∧
      LowThreeCenterAt M j (A j) (carry A j) (carry A (M-j))
        (carry A (j+1)) (carry A (M-(j+1))) ∧
      LowThreeCenterAt N j (U j) (carry U j) (carry U (N-j))
        (carry U (j+1)) (carry U (N-(j+1))) ∧
      LowThreeCenterAt K j (V j) (carry V j) (carry V (K-j))
        (carry V (j+1)) (carry V (K-(j+1))) ∧
      LowThreeCenterAt K j (X j) (carry X j) (carry X (K-j))
        (carry X (j+1)) (carry X (K-(j+1))) ∧
      LowThreeCenterAt K j (Y j) (carry Y j) (carry Y (K-j))
        (carry Y (j+1)) (carry Y (K-(j+1))) ∧
      LowThreeCenterAt K j (S j) (carry S j) (carry S (K-j))
        (carry S (j+1)) (carry S (K-(j+1))) ∧
      LowThreeDelayCenterAt M j (A j) (carry A j)
        (extended A M (M-j)) (extended A M (M-(j+1))) ∧
      LowThreeDelayCenterAt N j (U j) (carry U j)
        (extended U N (N-j)) (extended U N (N-(j+1))) :=
      ⟨actual_center_cut D M j dAd roomM,
        actual_center_cut C M j cAd roomM,
        actual_center_cut B M j bAd roomM,
        actual_center_cut A M j aAd roomM,
        actual_center_cut U N j uAd roomN,
        actual_center_cut V K j vAd roomK,
        actual_center_cut X K j xAd roomK,
        actual_center_cut Y K j yAd roomK,
        actual_center_cut S K j sAd roomK,
        actual_center_delay A M j roomM,
        actual_center_delay U N j roomN⟩
    refine ⟨step,?_⟩
    simpa only [LowThreeCenters,actualLowThreeColumns,actualLowThreeCutState,
      nWidth,kWidth] using centers

  have aLastDelay : extended A M (M-M)=9 := by
    have atZero : extended A M 0=(A 0+carry A 0)%10 := by
      simp only [extended,aAd.1,if_true,output]
    rw [Nat.sub_self,atZero,aHead]
    rfl
  have uLastDelay : extended U N (N-N)=0 := by
    have atZero : extended U N 0=(U 0+carry U 0)%10 := by
      simp only [extended,uAd.1,if_true,output]
    rw [Nat.sub_self,atZero,uHead]
    rfl
  have terminal : LowThreeTerminalCuts
      (actualLowThreeCutState a s r M)
      (actualLowThreeCutState a s r N)
      (actualLowThreeCutState a s r K) :=
    ⟨dMode,by simp only [Nat.sub_self,carry],
      cMode,by simp only [Nat.sub_self,carry],
      bMode,by simp only [Nat.sub_self,carry],
      aGrowth,by simp only [Nat.sub_self,carry],aLastDelay,
      uGrowing,by simp only [Nat.sub_self,carry],uLastDelay,
      vFlat,by simp only [Nat.sub_self,carry],
      xFlat,by simp only [Nat.sub_self,carry],
      yFlat,by simp only [Nat.sub_self,carry],
      sGrowing,by simp only [Nat.sub_self,carry]⟩
  refine ⟨retained,⟨transitions,terminal⟩,?_⟩
  intro fifteen dFive gammaZero epsilonZero
  have data := retained.2 fifteen dFive
  obtain ⟨six,gammaBound,epsilonBound,joint,
    cEleven,bFormula,aFormula,dLoFive,cLoFive,bLoFive,aLoFive,aHiFour,
    uFormula,vFormula,uLoFive,vLoFive,xThree,xHiThree,yHiThree,
    sSecondSixteen,pSecondFourteen,sThirdSmall,dFifthSmall,dLoSix,cFifth⟩ := data
  have ports := retained.1.1.2.2.2 (Or.inr fifteen)
  obtain ⟨uThree,uHiThree,uHiFour,vThree⟩ := ports
  have roomThree : 3<M := by omega
  have roomFour : 4<M := by omega
  have stepThree := (transitions 3 roomThree).1
  have stepFour := (transitions 4 roomFour).1

  -- Recover the actual C12 inlets using only its bounded carry equalities.
  have bLowSame := firstStep.2.1.2.2.2 3 (by omega)
  have cLowSame := secondStep.2.1.2.2.2 3 (by omega)
  have dLowSame := thirdStep.2.1.2.2.2 3 (by omega)
  have bHighSame := firstStep.2.1.2.2.2 (M-3) (by omega)
  have cHighSame := secondStep.2.1.2.2.2 (M-3) (by omega)
  have dHighSame := thirdStep.2.1.2.2.2 (M-3) (by omega)
  have bLowOriginal := history.first_lower.2.2
  have cLowOriginal := history.second_lower.2.2
  have dLowOriginal := history.third_lower.2.2
  have bHighOriginal := history.first_reverse.2.2
  have cHighOriginal := history.second_reverse.2.2
  have dHighOriginal := history.third_reverse.2.2
  have bLoThree : carry B 3=1 := bLowSame.symm.trans bLowOriginal
  have cLoThree : carry C 3=0 := cLowSame.symm.trans cLowOriginal
  have dLoThree : carry D 3=1 := dLowSame.symm.trans dLowOriginal
  have bHiThree : carry B (M-3)=0 := bHighSame.symm.trans bHighOriginal
  have cHiThree : carry C (M-3)=1 := cHighSame.symm.trans cHighOriginal
  have dHiThree : carry D (M-3)=1 := dHighSame.symm.trans dHighOriginal
  have dBoundThree : D 3≤18 := stepThree.dBound
  have dInnerFour : carry D (M-4)≤1 := stepThree.afterBounds.dHiBound
  have dOrdThree : carry D 4=(D 3+carry D 3)/10 :=
    stepThree.dOrd
  have dRefThree :
      carry D (M-3)=(D 3+carry D (M-4))/10 :=
    stepThree.dRef
  have cBoundThree : C 3≤18 := stepThree.cBound
  have cInnerFour : carry C (M-4)≤1 := stepThree.afterBounds.cHiBound
  have cOrdThree : carry C 4=(C 3+carry C 3)/10 :=
    stepThree.cOrd
  have cRefThree :
      carry C (M-3)=(C 3+carry C (M-4))/10 :=
    stepThree.cRef
  have bBoundThree : B 3≤18 := stepThree.bBound
  have bInnerFour : carry B (M-4)≤1 := stepThree.afterBounds.bHiBound
  have bOrdThree : carry B 4=(B 3+carry B 3)/10 :=
    stepThree.bOrd
  have bRefThree :
      carry B (M-3)=(B 3+carry B (M-4))/10 :=
    stepThree.bRef
  have dcThree : C 3=(D 3+carry D 3)%10+(D 3+carry D (M-4))%10 :=
    stepThree.dc
  have cbThree : B 3=(C 3+carry C 3)%10+(C 3+carry C (M-4))%10 :=
    stepThree.cb
  have baThree : A 3=(B 3+carry B 3)%10+(B 3+carry B (M-4))%10 :=
    stepThree.ba
  change A 3=15 at fifteen
  have prior :
      B 3=7 ∧ C 3=13 ∧ D 3=16 ∧
      carry B 4=0 ∧ carry C 4=1 ∧ carry D 4=1 ∧
      carry B (M-4)=0 ∧ carry C (M-4)=1 ∧ carry D (M-4)=0 := by
    omega
  obtain ⟨bThree,cThree,dThree,bLoFour,cLoFour,dLoFour,
    bHiFour,cHiFour,dHiFour⟩ := prior
  change A 4=6+2*carry C (M-5)+carry B (M-5) at aFormula
  change carry C (M-5)=0 at gammaZero
  change carry B (M-5)=0 at epsilonZero
  have aFour : A 4=6 := by omega
  change U 4=A 4+6 at uFormula
  change V 4+3=A 4 at vFormula
  have uFour : U 4=12 := by omega
  have vFour : V 4=3 := by omega
  change U 3=9 at uThree
  change V 3=2 at vThree
  change X 3=4 at xThree
  change carry U (N-4)=1 at uHiFour
  change carry A (M-4)=0 at aHiFour
  change carry Y (K-3)=1 at yHiThree
  change carry U 3=1 at sLowThree
  obtain ⟨sourceRoom,entryWidthAgain,outputWidth,uSecond,vCases,uAffine,
    uCuts,uDelay,uRefTwo,uRefThree,uCases,vLow,vHigh,xLow,yLow,xSecond,
    yEquation,sEquation,pEquation,sOrdinary,sReflected,pLower,pUpper,sCases⟩ :=
    columns
  have yLoThree : carry Y 3=1 := yLow
  have aLoThreeBound : carry A 3≤1 := stepThree.beforeBounds.aLoBound
  have aOrdThree : carry A 4=(A 3+carry A 3)/10 := stepThree.aOrd
  have uOrdThree : carry U 4=(U 3+carry U 3)/10 := stepThree.uOrd
  have vLoThreeBound : carry V 3≤1 := stepThree.beforeBounds.vLoBound
  have vOrdThree : carry V 4=(V 3+carry V 3)/10 := stepThree.vOrd
  have xLoThreeBound : carry X 3≤1 := stepThree.beforeBounds.xLoBound
  have xOrdThree : carry X 4=(X 3+carry X 3)/10 := stepThree.xOrd
  have aLoFour : carry A 4=1 := by omega
  have uLoFour : carry U 4=1 := by omega
  have vLoFour : carry V 4=0 := by omega
  have xLoFour : carry X 4=0 := by omega
  have vInnerFive : carry V (K-5)≤1 := stepFour.afterBounds.vHiBound
  have vRefFour : carry V (K-4)=(V 4+carry V (K-5))/10 := stepFour.vRef
  have vHiFour : carry V (K-4)=0 := by omega
  have vxFour : X 4=(V 4+carry V 4)%10+(V 4+carry V (K-5))%10 :=
    stepFour.vx
  have xSmallFour : X 4≤7 := by omega
  have xInnerFive : carry X (K-5)≤1 := stepFour.afterBounds.xHiBound
  have xRefFour : carry X (K-4)=(X 4+carry X (K-5))/10 := stepFour.xRef
  have xHiFour : carry X (K-4)=0 := by omega
  have xyThree : Y 3=(X 3+carry X 3)%10+(X 3+carry X (K-4))%10 :=
    stepThree.xy
  change carry X 3=1 at xLow
  have yThree : Y 3=9 := by omega
  have yOrdThree : carry Y 4=(Y 3+carry Y 3)/10 := stepThree.yOrd
  have yInnerFour : carry Y (K-4)≤1 := stepThree.afterBounds.yHiBound
  have yRefThree : carry Y (K-3)=(Y 3+carry Y (K-4))/10 := stepThree.yRef
  have yLoFour : carry Y 4=1 := by omega
  have yHiFour : carry Y (K-4)=1 := by omega
  have ysThree : S 3=(Y 3+carry Y 3)%10+(Y 3+carry Y (K-4))%10 :=
    stepThree.ys
  have sThree : S 3=0 := by omega
  have sLoThreeBound : carry S 3≤1 := stepThree.beforeBounds.sLoBound
  have sOrdThree : carry S 4=(S 3+carry S 3)/10 := stepThree.sOrd
  have sLoFour : carry S 4=0 := by omega
  have aDelayFour : extended A M (M-4)=(A 3+carry A (M-4))%10 :=
    stepThree.aDelay
  have uDelayFour : extended U N (N-4)=(U 3+carry U (N-4))%10 :=
    stepThree.uDelay
  have aDelayValue : extended A M (M-4)=5 := by omega
  have uDelayValue : extended U N (N-4)=0 := by omega
  refine ⟨xSmallFour,yThree,sThree,stepThree.afterBounds.sHiBound,?_⟩
  change LowThreeCutState.mk
      (carry D 4) (carry C 4) (carry B 4) (carry A 4) (carry U 4)
      (carry V 4) (carry X 4) (carry Y 4) (carry S 4)
      (carry D (M-4)) (carry C (M-4)) (carry B (M-4))
      (carry A (M-4)) (carry U (N-4)) (carry V (K-4))
      (carry X (K-4)) (carry Y (K-4)) (carry S (K-4))
      (extended A M (M-4)) (extended U N (N-4)) =
    LowThreeCutState.mk 1 1 0 1 1 0 0 1 0
      0 1 0 0 1 0 0 1 (carry S (K-4)) 5 0
  congr 1 <;> omega


/- The following fixed witnesses live only in the necessary relation.
They assert neither a row function nor an actual-history occurrence.
The actual entry theorem leaves sigma unresolved; the path selects
sigma=1 only as a projected branch, without asserting it occurs. -/

def lowThreeZeroState : LowThreeCutState :=
  { dLo := 0, cLo := 0, bLo := 0, aLo := 0, uLo := 0, vLo := 0, xLo := 0, yLo := 0, sLo := 0, dHi := 0, cHi := 0, bHi := 0, aHi := 0, uHi := 0, vHi := 0, xHi := 0, yHi := 0, sHi := 0, aDelay := 0, uDelay := 0 }

def lowThreeZeroColumns : LowThreeColumns :=
  { d := 0, c := 0, b := 0, a := 0, u := 0, v := 0, x := 0, y := 0, s := 0 }

def lowThreeProjectedState (stage : Nat) : LowThreeCutState :=
  if stage=0 then lowThreeFourthState 1 else
  if stage=1 then { dLo := 0, cLo := 1, bLo := 0, aLo := 0, uLo := 1, vLo := 0, xLo := 0, yLo := 1, sLo := 0, dHi := 0, cHi := 0, bHi := 0, aHi := 0, uHi := 0, vHi := 1, xHi := 0, yHi := 0, sHi := 1, aDelay := 6, uDelay := 2 } else
  if stage=2 then { dLo := 0, cLo := 0, bLo := 0, aLo := 0, uLo := 0, vLo := 1, xLo := 0, yLo := 0, sLo := 1, dHi := 0, cHi := 0, bHi := 0, aHi := 0, uHi := 0, vHi := 1, xHi := 0, yHi := 0, sHi := 0, aDelay := 2, uDelay := 8 } else
  if stage=3 then { dLo := 0, cLo := 0, bLo := 0, aLo := 0, uLo := 0, vLo := 1, xLo := 0, yLo := 0, sLo := 0, dHi := 0, cHi := 0, bHi := 0, aHi := 0, uHi := 0, vHi := 0, xHi := 0, yHi := 1, sHi := 0, aDelay := 0, uDelay := 2 } else
  if stage=4 then { dLo := 0, cLo := 0, bLo := 0, aLo := 0, uLo := 0, vLo := 0, xLo := 0, yLo := 1, sLo := 0, dHi := 0, cHi := 0, bHi := 0, aHi := 0, uHi := 0, vHi := 0, xHi := 0, yHi := 0, sHi := 0, aDelay := 0, uDelay := 0 } else
  lowThreeZeroState

def lowThreeProjectedColumns (stage : Nat) : LowThreeColumns :=
  if stage=0 then { d := 5, c := 11, b := 3, a := 6, u := 12, v := 3, x := 7, y := 14, s := 9 } else
  if stage=1 then { d := 0, c := 0, b := 1, a := 2, u := 8, v := 11, x := 3, y := 6, s := 13 } else
  if stage=2 then { d := 0, c := 0, b := 0, a := 0, u := 2, v := 10, x := 1, y := 2, s := 5 } else
  if stage=3 then { d := 0, c := 0, b := 0, a := 0, u := 0, v := 2, x := 5, y := 10, s := 0 } else
  if stage=4 then { d := 0, c := 0, b := 0, a := 0, u := 0, v := 0, x := 0, y := 0, s := 1 } else
  lowThreeZeroColumns

def lowThreeZeroExitState : LowThreeCutState :=
  { dLo := 0, cLo := 0, bLo := 0, aLo := 0, uLo := 0, vLo := 0, xLo := 0, yLo := 0, sLo := 0, dHi := 0, cHi := 0, bHi := 1, aHi := 0, uHi := 0, vHi := 0, xHi := 0, yHi := 0, sHi := 0, aDelay := 1, uDelay := 1 }

def lowThreeZeroExitColumns : LowThreeColumns :=
  { d := 0, c := 0, b := 0, a := 1, u := 1, v := 1, x := 2, y := 4, s := 8 }

theorem fixed_low_three_projected_path :
    LowThreeCutStep (lowThreeProjectedState 0) (lowThreeProjectedState 1) ∧
    LowThreeCutStep (lowThreeProjectedState 1) (lowThreeProjectedState 2) ∧
    LowThreeCutStep (lowThreeProjectedState 2) (lowThreeProjectedState 3) ∧
    LowThreeCutStep (lowThreeProjectedState 3) (lowThreeProjectedState 4) ∧
    LowThreeCutStep (lowThreeProjectedState 4) (lowThreeProjectedState 5) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨lowThreeProjectedColumns 0,?_⟩
    constructor
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    all_goals decide
  · refine ⟨lowThreeProjectedColumns 1,?_⟩
    constructor
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    all_goals decide
  · refine ⟨lowThreeProjectedColumns 2,?_⟩
    constructor
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    all_goals decide
  · refine ⟨lowThreeProjectedColumns 3,?_⟩
    constructor
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    all_goals decide
  · refine ⟨lowThreeProjectedColumns 4,?_⟩
    constructor
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    all_goals decide

theorem low_three_zero_self_loop :
    LowThreeCutStep lowThreeZeroState lowThreeZeroState := by
  refine ⟨lowThreeZeroColumns,?_⟩
  constructor
  · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  all_goals decide

theorem low_three_zero_centers (M j : Nat) :
    LowThreeCenters lowThreeZeroColumns lowThreeZeroState lowThreeZeroState M j := by
  simp [LowThreeCenters,LowThreeCenterAt,LowThreeDelayCenterAt,
    lowThreeZeroColumns,lowThreeZeroState]

theorem low_three_zero_not_terminal :
    ¬ LowThreeTerminalCuts lowThreeZeroState lowThreeZeroState lowThreeZeroState := by
  decide

theorem low_three_zero_can_leave :
    LowThreeCutStep lowThreeZeroState lowThreeZeroExitState ∧
    lowThreeZeroExitState≠lowThreeZeroState := by
  constructor
  · refine ⟨lowThreeZeroExitColumns,?_⟩
    constructor
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    all_goals decide
  · intro same
    have impossible := congrArg LowThreeCutState.bHi same
    change (1 : Nat)=0 at impossible
    omega

theorem no_strict_nat_rank_on_necessary_relation :
    ¬ ∃ rank : LowThreeCutState → Nat,
      ∀ left right, LowThreeCutStep left right → rank right<rank left := by
  intro ranked
  obtain ⟨rank,decreases⟩ := ranked
  have impossible := decreases lowThreeZeroState lowThreeZeroState low_three_zero_self_loop
  omega


end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeCutDynamics
