import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
import Actual196OuterTenReturnThirdColumnsCore

/-!
SOURCE_ONLY_UNCOMPILED.
The selected ten-entry i=2 event is retained on the same actual rows.
The earlier ordinary-ten return owner is reused only at genuine past
return edges. Its 34/30-pair source support is never applied to the
head11 exit. The current i=4 result and all original hypotheses remain.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory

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

private theorem grow_balance
    {a lo hi delay loNext hiNext delayNext out : Nat}
    (cell : GrowCell a lo hi delay loNext hiNext delayNext out)
    (B : Nat) (balance : delay+lo=B+hi)
    (lower : B≤out) (upper : out≤B+9) :
    loNext=hi ∧ delayNext+loNext+B=out+hiNext := by
  have step := Direct196Overflow.AZeroNineBalance.bounded_output_balance
    a hiNext lo hi delay B out cell.aBound cell.hiNextBound cell.loBound
    cell.reflected.symm balance cell.emitted.symm lower upper
  refine ⟨cell.ordinary.trans step.1,?_⟩
  simpa only [cell.delayed,cell.ordinary] using step.2

private theorem terminal_second_cell
    {v x y s p vl vb xl xb yl yb sl sb sh sd sdNext : Nat}
    (vc : FlatCell v 0 0 vl vb x)
    (xc : FlatCell x 1 1 xl xb y)
    (yc : FlatCell y 1 1 yl yb s)
    (sc : GrowCell s 0 sh sd sl sb sdNext p)
    (balance : sd=7+sh) (lower : 14≤p) (upper : p≤17) :
    (v=8 ∨ v=9) ∧ vl=0 ∧ vb=0 ∧ xl=1 ∧ yl=1 ∧
    x=2*v ∧ y+19=4*v+xb ∧ s+19=2*y+yb ∧
    p+10*sl=s+7+sh ∧
    (s=7 ∨ s=8 ∨ s=9 ∨ s=16 ∨ s=17 ∨ s=18) := by
  rcases vc with ⟨va,vlb,vhb,vln,vbn,vq,vr,ve⟩
  rcases xc with ⟨xa,xlb,xhb,xln,xbn,xq,xr,xe⟩
  rcases yc with ⟨ya,ylb,yhb,yln,ybn,yq,yr,ye⟩
  rcases sc with ⟨sa,slb,shb,sln,sbn,sq,sr,ds,se⟩
  have vCases : v=8 ∨ v=9 := by omega
  refine ⟨vCases,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- Exact actual terminal-column constraints. The two source-second
alternatives are not paired with independent choices of V2 or a carry.
The coefficient9 reflected-cut exception remains in the full equations. -/
def TenTwoExitColumnsAt (N K W : Nat) (U V X Y S P : Nat → Nat) : Prop :=
  4<N ∧ N+1=K ∧ K+1=W ∧
  ((U 1=7 ∧ carry U 2=0) ∨ (U 1=16 ∧ carry U 2=1)) ∧
  (V 2=8 ∨ V 2=9) ∧
  U 2+7=V 2+9*carry U (N-2) ∧
  carry U 3=carry U (N-2) ∧
  extended U N (N-3)+carry U 3+7=V 2+carry U (N-3) ∧
  carry U (N-2)≤1 ∧ carry U (N-3)≤1 ∧
  (U 2=1 ∨ U 2=2 ∨ U 2=10 ∨ U 2=11) ∧
  carry V 3=0 ∧ carry V (K-3)=0 ∧
  carry X 3=1 ∧ carry Y 3=1 ∧
  X 2=2*(V 2) ∧
  Y 2+19=4*(V 2)+carry X (K-3) ∧
  S 2+19=2*(Y 2)+carry Y (K-3) ∧
  P 2+10*carry S 3=S 2+7+carry S (K-2) ∧
  carry S 3=S 2/10 ∧
  carry S (K-2)=(S 2+carry S (K-3))/10 ∧
  14≤P 2 ∧ P 2≤17 ∧
  (S 2=7 ∨ S 2=8 ∨ S 2=9 ∨ S 2=16 ∨ S 2=17 ∨ S 2=18)

private theorem ten_two_exit_columns
    (N K W : Nat) (U V X Y S P : Nat → Nat)
    (uAd : Admissible N U) (vAd : Admissible K V)
    (xAd : Admissible K X) (yAd : Admissible K Y) (sAd : Admissible K S)
    (width : N+1=K) (nextWidth : K+1=W) (room : 4<N)
    (uGrowing : carry U N=1) (vFlat : carry V K=0)
    (xFlat : carry X K=0) (yFlat : carry Y K=0) (sGrowing : carry S K=1)
    (uv : ∀ j,j<K → nextColumns U N j=V j)
    (vx : ∀ j,j<K → nextColumns V K j=X j)
    (xy : ∀ j,j<K → nextColumns X K j=Y j)
    (ys : ∀ j,j<K → nextColumns Y K j=S j)
    (sp : ∀ j,j<W → nextColumns S K j=P j)
    (vHead : V 0=1) (xHead : X 0=2) (yHead : Y 0=5) (sHead : S 0=11)
    (vSecond : V 1=8) (xSecond : X 1=16) (ySecond : Y 1=13)
    (sSecond : S 1=7)
    (vHigh2 : carry V (K-2)=0) (xHigh2 : carry X (K-2)=1)
    (yHigh2 : carry Y (K-2)=1)
    (source : (U 1=7 ∧ carry U 2=0) ∨ (U 1=16 ∧ carry U 2=1))
    (pLower : 14≤P 2) (pUpper : P 2≤17) :
    TenTwoExitColumnsAt N K W U V X Y S P := by
  have vLow2 : carry V 2=0 := by
    change (V 1+(V 0+0)/10)/10=0
    rw [vSecond,vHead]
  have xLow2 : carry X 2=1 := by
    change (X 1+(X 0+0)/10)/10=1
    rw [xSecond,xHead]
  have yLow2 : carry Y 2=1 := by
    change (Y 1+(Y 0+0)/10)/10=1
    rw [ySecond,yHead]
  have sLow2 : carry S 2=0 := by
    change (S 1+(S 0+0)/10)/10=0
    rw [sSecond,sHead]
  have uBit2 := carry_bounded U N uAd.2.2.1 (N-2) (by omega)
  have uBit3 := carry_bounded U N uAd.2.2.1 (N-3) (by omega)
  have sBit2 := carry_bounded S K sAd.2.2.1 (K-2) (by omega)
  have uDelayed := folded_delay_update U N 1 (by omega) uAd.2.2.2.1
  have sDelayed := folded_delay_update S K 1 (by omega) sAd.2.2.2.1
  have uIndex : N-1-1=N-2 := by omega
  have sIndex : K-1-1=K-2 := by omega
  rw [uIndex] at uDelayed
  rw [sIndex,sSecond] at sDelayed
  have uBalance2 : extended U N (N-2)+carry U 2=7+carry U (N-2) := by
    rcases source with seven | sixteen
    · rw [seven.1] at uDelayed
      omega
    · rw [sixteen.1] at uDelayed
      omega
  have sBalance2 : extended S K (K-2)=7+carry S (K-2) := by omega
  have uc2 := actual_grow_cell U N 2 (V 2) uAd (by omega) uGrowing (uv 2 (by omega))
  have vc2 := actual_flat_cell V K 2 (X 2) vAd (by omega) vFlat (vx 2 (by omega))
  have xc2 := actual_flat_cell X K 2 (Y 2) xAd (by omega) xFlat (xy 2 (by omega))
  have yc2 := actual_flat_cell Y K 2 (S 2) yAd (by omega) yFlat (ys 2 (by omega))
  have sc2 := actual_grow_cell S K 2 (P 2) sAd (by omega) sGrowing (sp 2 (by omega))
  rw [vLow2,vHigh2] at vc2
  rw [xLow2,xHigh2] at xc2
  rw [yLow2,yHigh2] at yc2
  rw [sLow2] at sc2
  obtain ⟨vCases,vl3,vb3,xl3,yl3,xTwo,yTwo,sTwo,pTwo,sCases⟩ :=
    terminal_second_cell vc2 xc2 yc2 sc2 sBalance2 pLower pUpper
  have uAdvance := grow_balance uc2 7 uBalance2 (by omega) (by omega)
  have uThird : U 2+7=V 2+9*carry U (N-2) := by
    have equation := uc2.emitted
    have quotient := uc2.ordinary
    have sameCut := uAdvance.1
    omega
  have uCases : U 2=1 ∨ U 2=2 ∨ U 2=10 ∨ U 2=11 := by omega
  refine ⟨room,width,nextWidth,source,vCases,uThird,uAdvance.1,
    uAdvance.2,uBit2,uBit3,uCases,vl3,vb3,xl3,yl3,xTwo,yTwo,sTwo,
    pTwo,?_,sc2.reflected,pLower,pUpper,sCases⟩
  simpa only [Nat.add_zero] using sc2.ordinary

theorem same_ten_two_event
    (r s W L i : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)  :
    ((EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) Q)) ∧
    (i=2 → TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))) :=
  by
  have held := same_ten_four_event r s W L i Q B history entry rows event
  refine ⟨held,?_⟩
  intro atTwo
  subst i
  obtain ⟨route,vSecond,vInner,xSecond,xInner,ySecond,yInner,source⟩ := entry
  obtain ⟨time,uHead,vHead,xHead,yHead,sHead,uGrowing,vFlat,xFlat,yFlat,
    vOuter,xOuter,yOuter,width⟩ := route
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kWidth,wWidth,sGrowing,pFlat,rFlat,qGrowing,
    bFlat,sp,mapP,mapR,mapQ,sZero,sOne,pZero,pOne,rZero,rOne,qZero,qOne,
    pOuter,rOuter,guards,nonlow,restrictions⟩ := rows
  obtain ⟨iLower,iRoom,center,even,prefix,sourcePrefix,pIn,pOut,rIn,rOut,
    qIn,pLower,pUpper,rLower,qUpper,pInner,rInner,pEquation,rEquation,
    qNotThree,qNotEight,pFifteen,pSeventeen⟩ := event
  have room : 4<ActualWidth s := by omega
  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  have yMap := history.2.2.1 (s+3) (by omega)
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  change carry (ActualColumns (s+1)) (ActualWidth (s+1))=0 at vFlat
  change carry (ActualColumns (s+2)) (ActualWidth (s+2))=0 at xFlat
  change carry (ActualColumns (s+3)) (ActualWidth (s+3))=0 at yFlat
  have vWidth : ActualWidth (s+1)=ActualWidth r := by
    have step := uMap.1
    rw [nextWidth,uGrowing] at step
    simp only [Nat.one_ne_zero,if_false] at step
    omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have sTime : (s+3)+1=r := by omega
  have xWidth : ActualWidth (s+2)=ActualWidth r := by
    have step := vMap.1
    rw [xTime,nextWidth,vFlat] at step
    simp only [if_true] at step
    omega
  have yWidth : ActualWidth (s+3)=ActualWidth r := by
    have step := xMap.1
    rw [yTime,nextWidth,xFlat] at step
    simp only [if_true] at step
    omega
  have uv : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns s) (ActualWidth s) j=ActualColumns (s+1) j := by
    intro j inside
    exact (uMap.2 j (by omega)).symm
  have vx : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns (s+1)) (ActualWidth r) j=ActualColumns (s+2) j := by
    intro j inside
    have step := vMap.2 j (by simpa only [xTime,xWidth] using inside)
    rw [xTime,vWidth] at step
    exact step.symm
  have xy : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns (s+2)) (ActualWidth r) j=ActualColumns (s+3) j := by
    intro j inside
    have step := xMap.2 j (by simpa only [yTime,yWidth] using inside)
    rw [yTime,xWidth] at step
    exact step.symm
  have ys : ∀ j,j<ActualWidth r →
      nextColumns (ActualColumns (s+3)) (ActualWidth r) j=ActualColumns r j := by
    intro j inside
    have step := yMap.2 j (by simpa only [sTime] using inside)
    rw [sTime,yWidth] at step
    exact step.symm
  rw [vWidth] at vAd vFlat vInner
  rw [xWidth] at xAd xFlat xInner
  rw [yWidth] at yAd yFlat yInner
  have index : ActualWidth r-1-1=ActualWidth r-2 := by omega
  rw [index] at vInner xInner yInner
  have suppliedSource :
      (ActualColumns s 1=7 ∧ carry (ActualColumns s) 2=0) ∨
      (ActualColumns s 1=16 ∧ carry (ActualColumns s) 2=1) := by
    rcases source with seven | sixteen
    · exact Or.inl ⟨seven.1,seven.2.2⟩
    · exact Or.inr ⟨sixteen.1,sixteen.2.2⟩

  exact ten_two_exit_columns
    (ActualWidth s) (ActualWidth r) W
    (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
    (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
    uAd vAd xAd yAd sAd width.symm kWidth room
    uGrowing vFlat xFlat yFlat sGrowing uv vx xy ys sp
    vHead xHead yHead sZero vSecond xSecond ySecond sOne
    vInner xInner yInner suppliedSource pLower pUpper

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_second_room (t : Nat) : 1<ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

private theorem actual_reflected_second (t : Nat) :
    ActualHigh t=
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))/10 := by
  have admissible := actual_admissible t
  exact (folded_carry_transition (ActualColumns t) (ActualWidth t)
    1 (actual_second_room t) admissible.2.2.2.1).2

private theorem actual_growing_second (t : Nat)
    (growing : ActualGrowth t=1) (large : 10≤ActualHead t) :
    ActualColumns (t+1) 1=
      (ActualColumns t 1+1)%10+(ActualHead t+ActualHigh t)%10 := by
  let Q := ActualColumns t
  let W := ActualWidth t
  have admissible : Admissible W Q := actual_admissible t
  have headBound : ActualHead t≤18 := admissible.2.2.1 0 admissible.1
  have low : carry Q 1=1 := by
    change (ActualHead t+0)/10=1
    omega
  have delayed : extended Q W (W-1)=
      (ActualHead t+ActualHigh t)%10 := by
    simpa only [Nat.zero_add,Nat.sub_zero] using
      (folded_delay_update Q W 0 admissible.1 admissible.2.2.2.1)
  change nextColumns Q W 1=_
  rw [folded_emission_overflow Q W 1 (actual_second_room t) growing,
    delayed,low]

private theorem actual_flat_second (t : Nat)
    (flat : ActualGrowth t=0) (small : ActualHead t≤9) :
    ActualColumns (t+1) 1=
      ActualColumns t 1%10+
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))%10 := by
  have admissible := actual_admissible t
  have low : carry (ActualColumns t) 1=0 := by
    change ActualHead t/10=0
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le small)
  change nextColumns (ActualColumns t) (ActualWidth t) 1=_
  simpa only [low,Nat.add_zero] using
    (folded_emission_no_overflow (ActualColumns t) (ActualWidth t)
      1 (actual_second_room t) admissible.2.2.2.1 flat)

private def thirdProjection (x y e f g h : Nat) : Nat × Nat :=
  let a := (y+e)/10
  let p1 := (x+1)%10+(10+(x+a)/10)%10
  let p2 := (y+(x+1)/10)%10+(x+a)%10
  let b := (p2+f)/10
  let r1 := p1%10+(p1+b)%10
  let r2 := (p2+p1/10)%10+(p2+f)%10
  let c := (r2+g)/10
  let q1 := r1%10+(r1+c)%10
  let q2 := (r2+r1/10)%10+(r2+g)%10
  let d := (q2+h)/10
  let u1 := q1%10+(q1+d)%10
  let u2 := (q2+q1/10)%10+(q2+h)%10
  (u1,u2)

private theorem projection_of_rows
    (x y e f g h p1 p2 r1 r2 q1 q2 u1 u2 : Nat)
    (pOne : p1=(x+1)%10+(10+(x+(y+e)/10)/10)%10)
    (pTwo : p2=(y+(x+1)/10)%10+(x+(y+e)/10)%10)
    (rOne : r1=p1%10+(p1+(p2+f)/10)%10)
    (rTwo : r2=(p2+p1/10)%10+(p2+f)%10)
    (qOne : q1=r1%10+(r1+(r2+g)/10)%10)
    (qTwo : q2=(r2+r1/10)%10+(r2+g)%10)
    (uOne : u1=q1%10+(q1+(q2+h)/10)%10)
    (uTwo : u2=(q2+q1/10)%10+(q2+h)%10) :
    thirdProjection x y e f g h=(u1,u2) := by
  subst p1
  subst p2
  subst r1
  subst r2
  subst q1
  subst q2
  subst u1
  subst u2
  rfl

private theorem actual_ten_time_positive (t : Nat)
    (head : ActualHead t=10) : 0<t := by
  by_cases zero : t=0
  · subst t
    change (7 : Nat)=10 at head
    omega
  · exact Nat.pos_of_ne_zero zero

private theorem actual_third_room (t : Nat) (positive : 0<t) :
    2<ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

private theorem actual_third_inner_bit (t : Nat) :
    carry (ActualColumns t) (ActualWidth t-1-2)≤1 := by
  have admissible := actual_admissible t
  exact carry_bounded (ActualColumns t) (ActualWidth t)
    admissible.2.2.1 (ActualWidth t-1-2)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

private theorem actual_reflected_third (t : Nat) (positive : 0<t) :
    carry (ActualColumns t) (ActualWidth t-1-1)=
      (ActualColumns t 2+
        carry (ActualColumns t) (ActualWidth t-1-2))/10 := by
  have admissible := actual_admissible t
  have row := (folded_carry_transition (ActualColumns t) (ActualWidth t)
    2 (actual_third_room t positive) admissible.2.2.2.1).2
  have index : ActualWidth t-2=ActualWidth t-1-1 := by omega
  simpa only [index] using row

private theorem actual_growing_third (t low : Nat)
    (positive : 0<t) (growing : ActualGrowth t=1)
    (lowValue : carry (ActualColumns t) 2=low) :
    ActualColumns (t+1) 2=
      (ActualColumns t 2+low)%10+
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))%10 := by
  let Q := ActualColumns t
  let W := ActualWidth t
  have admissible : Admissible W Q := actual_admissible t
  have delayed : extended Q W (W-2)=
      (Q 1+carry Q (W-1-1))%10 :=
    folded_delay_update Q W 1 (actual_second_room t) admissible.2.2.2.1
  change nextColumns Q W 2=_
  rw [folded_emission_overflow Q W 2 (actual_third_room t positive) growing,
    delayed,lowValue]

private theorem actual_flat_third (t : Nat)
    (positive : 0<t) (flat : ActualGrowth t=0) :
    ActualColumns (t+1) 2=
      (ActualColumns t 2+carry (ActualColumns t) 2)%10+
      (ActualColumns t 2+
        carry (ActualColumns t) (ActualWidth t-1-2))%10 := by
  have admissible := actual_admissible t
  change nextColumns (ActualColumns t) (ActualWidth t) 2=_
  exact folded_emission_no_overflow (ActualColumns t) (ActualWidth t)
    2 (actual_third_room t positive) admissible.2.2.2.1 flat

private theorem actual_low_two_small_head (t : Nat)
    (small : ActualHead t≤9) :
    carry (ActualColumns t) 2=ActualColumns t 1/10 := by
  have low : carry (ActualColumns t) 1=0 := by
    change ActualHead t/10=0
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le small)
  change (ActualColumns t 1+carry (ActualColumns t) 1)/10=_
  rw [low,Nat.add_zero]

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem actual_ten_return_third_projection_with_ports
    (s : Nat) (edge : FourStepTenReturn s) :
    thirdProjection (ActualColumns s 1) (ActualColumns s 2)
      (carry (ActualColumns s) (ActualWidth s-1-2))
      (carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-2))
      (carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-2))
      (carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-2))=
      (ActualColumns (s+4) 1,ActualColumns (s+4) 2) := by
  rcases edge with
    ⟨sHead,pHead,rHead,qHead,_uHead,growing,pFlat,rFlat,qFlat,_width⟩
  have positive : 0<s := actual_ten_time_positive s sHead
  let x := ActualColumns s 1
  let y := ActualColumns s 2
  let e := carry (ActualColumns s) (ActualWidth s-1-2)
  let f := carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-2)
  let g := carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-2)
  let h := carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-2)
  have sourceLow : carry (ActualColumns s) 2=(x+1)/10 := by
    have first : carry (ActualColumns s) 1=1 := by
      change (ActualHead s+0)/10=1
      rw [sHead]
    change (x+carry (ActualColumns s) 1)/10=_
    rw [first]
  have pOne : ActualColumns (s+1) 1=
      (x+1)%10+(10+(x+(y+e)/10)/10)%10 := by
    have row := actual_growing_second s growing (by omega)
    rw [sHead,actual_reflected_second s,actual_reflected_third s positive] at row
    exact row
  have pTwo : ActualColumns (s+1) 2=
      (y+(x+1)/10)%10+(x+(y+e)/10)%10 := by
    have row := actual_growing_third s ((x+1)/10) positive growing sourceLow
    rw [actual_reflected_third s positive] at row
    exact row
  have rOne : ActualColumns (s+2) 1=
      ActualColumns (s+1) 1%10+
      (ActualColumns (s+1) 1+(ActualColumns (s+1) 2+f)/10)%10 := by
    have row := actual_flat_second (s+1) pFlat (by omega)
    rw [actual_reflected_third (s+1) (by omega)] at row
    exact row
  have rTwo : ActualColumns (s+2) 2=
      (ActualColumns (s+1) 2+ActualColumns (s+1) 1/10)%10+
      (ActualColumns (s+1) 2+f)%10 := by
    have row := actual_flat_third (s+1) (by omega) pFlat
    rw [actual_low_two_small_head (s+1) (by omega)] at row
    exact row
  have qOne : ActualColumns (s+3) 1=
      ActualColumns (s+2) 1%10+
      (ActualColumns (s+2) 1+(ActualColumns (s+2) 2+g)/10)%10 := by
    have row := actual_flat_second (s+2) rFlat (by omega)
    rw [actual_reflected_third (s+2) (by omega)] at row
    exact row
  have qTwo : ActualColumns (s+3) 2=
      (ActualColumns (s+2) 2+ActualColumns (s+2) 1/10)%10+
      (ActualColumns (s+2) 2+g)%10 := by
    have row := actual_flat_third (s+2) (by omega) rFlat
    rw [actual_low_two_small_head (s+2) (by omega)] at row
    exact row
  have uOne : ActualColumns (s+4) 1=
      ActualColumns (s+3) 1%10+
      (ActualColumns (s+3) 1+(ActualColumns (s+3) 2+h)/10)%10 := by
    have row := actual_flat_second (s+3) qFlat (by omega)
    rw [actual_reflected_third (s+3) (by omega)] at row
    exact row
  have uTwo : ActualColumns (s+4) 2=
      (ActualColumns (s+3) 2+ActualColumns (s+3) 1/10)%10+
      (ActualColumns (s+3) 2+h)%10 := by
    have row := actual_flat_third (s+3) (by omega) qFlat
    rw [actual_low_two_small_head (s+3) (by omega)] at row
    exact row
  exact projection_of_rows x y e f g h
    (ActualColumns (s+1) 1) (ActualColumns (s+1) 2)
    (ActualColumns (s+2) 1) (ActualColumns (s+2) 2)
    (ActualColumns (s+3) 1) (ActualColumns (s+3) 2)
    (ActualColumns (s+4) 1) (ActualColumns (s+4) 2)
    pOne pTwo rOne rTwo qOne qTwo uOne uTwo


/-- The four projection inputs are the actual reflected carries of the
four selected rows, with their own widths. -/
def TenLastReturnColumnsAt (z : Nat) : Prop :=
  FourStepTenReturn z ∧
  carry (ActualColumns z) (ActualWidth z-1-2)≤1 ∧
  carry (ActualColumns (z+1)) (ActualWidth (z+1)-1-2)≤1 ∧
  carry (ActualColumns (z+2)) (ActualWidth (z+2)-1-2)≤1 ∧
  carry (ActualColumns (z+3)) (ActualWidth (z+3)-1-2)≤1 ∧
  thirdProjection (ActualColumns z 1) (ActualColumns z 2)
    (carry (ActualColumns z) (ActualWidth z-1-2))
    (carry (ActualColumns (z+1)) (ActualWidth (z+1)-1-2))
    (carry (ActualColumns (z+2)) (ActualWidth (z+2)-1-2))
    (carry (ActualColumns (z+3)) (ActualWidth (z+3)-1-2))=
    (ActualColumns (z+4) 1,ActualColumns (z+4) 2)

private theorem actual_last_ten_columns
    (z : Nat) (edge : FourStepTenReturn z) : TenLastReturnColumnsAt z := by
  exact ⟨edge,actual_third_inner_bit z,actual_third_inner_bit (z+1),
    actual_third_inner_bit (z+2),actual_third_inner_bit (z+3),
    actual_ten_return_third_projection_with_ports z edge⟩


/-- The adjacent third coefficients force correlations between the
four reflected bits that the coarse second-column relation omits. -/
private theorem scalar_return_endpoint_blocked
    (x y e f g h p1 p2 r1 r2 q1 q2 u1 : Nat)
    (yBound : y≤18) (eBit : e≤1) (fBit : f≤1)
    (gBit : g≤1) (hBit : h≤1)
    (pOne : p1=(x+1)%10+(10+(x+(y+e)/10)/10)%10)
    (pTwo : p2=(y+(x+1)/10)%10+(x+(y+e)/10)%10)
    (rOne : r1=p1%10+(p1+(p2+f)/10)%10)
    (rTwo : r2=(p2+p1/10)%10+(p2+f)%10)
    (qOne : q1=r1%10+(r1+(r2+g)/10)%10)
    (qTwo : q2=(r2+r1/10)%10+(r2+g)%10)
    (uOne : u1=q1%10+(q1+(q2+h)/10)%10)
    (transition : TenSecondTransition x u1) :
    u1≠7 ∧ u1≠16 := by
  have aBit : (y+e)/10≤1 := by omega
  have rBound : r2≤18 := by omega
  have qBound : q2≤18 := by omega
  have cBit : (r2+g)/10≤1 := by omega
  have dBit : (q2+h)/10≤1 := by omega
  refine ⟨?_,?_⟩
  · intro seven
    have xCases : x=4 ∨ x=13 := by
      unfold TenSecondTransition at transition
      omega
    have pFirst : p1=5 := by
      rcases xCases with rfl | rfl <;> omega
    have pBound : p2≤14 := by
      rcases xCases with rfl | rfl <;> omega
    have bBit : (p2+f)/10≤1 := by omega
    have rShape : r1=10+(p2+f)/10 := by omega
    have qShape : q1=2*((p2+f)/10)+(r2+g)/10 := by omega
    have actualBits :
        (p2+f)/10=1 ∧ (r2+g)/10=1 ∧ (q2+h)/10=1 := by omega
    have rSmall : r2≤9 := by omega
    have rAlias : r2=9 ∧ g=1 := by omega
    have qZero : q2=0 := by omega
    omega
  · intro sixteen
    have xCases : x=6 ∨ x=15 := by
      unfold TenSecondTransition at transition
      omega
    have pFirst : p1=7 := by
      rcases xCases with rfl | rfl <;> omega
    have pLower : 5≤p2 := by
      rcases xCases with rfl | rfl <;> omega
    have pBound : p2≤16 := by
      rcases xCases with rfl | rfl <;> omega
    have bBit : (p2+f)/10≤1 := by omega
    have rShape : r1=14+(p2+f)/10 := by omega
    have qShape : q1=8+2*((p2+f)/10)+(r2+g)/10 := by omega
    have actualBits :
        (p2+f)/10=0 ∧ (r2+g)/10=0 ∧ (q2+h)/10=0 := by omega
    have rLarge : 10≤r2 := by omega
    omega

private theorem projection_endpoint_blocked
    (x y e f g h : Nat)
    (yBound : y≤18) (eBit : e≤1) (fBit : f≤1)
    (gBit : g≤1) (hBit : h≤1)
    (transition : TenSecondTransition x (thirdProjection x y e f g h).1) :
    (thirdProjection x y e f g h).1≠7 ∧
    (thirdProjection x y e f g h).1≠16 := by
  let a := (y+e)/10
  let p1 := (x+1)%10+(10+(x+a)/10)%10
  let p2 := (y+(x+1)/10)%10+(x+a)%10
  let b := (p2+f)/10
  let r1 := p1%10+(p1+b)%10
  let r2 := (p2+p1/10)%10+(p2+f)%10
  let c := (r2+g)/10
  let q1 := r1%10+(r1+c)%10
  let q2 := (r2+r1/10)%10+(r2+g)%10
  let d := (q2+h)/10
  let u1 := q1%10+(q1+d)%10
  change u1≠7 ∧ u1≠16
  have actualTransition : TenSecondTransition x u1 := transition
  exact scalar_return_endpoint_blocked x y e f g h p1 p2 r1 r2 q1 q2 u1
    yBound eBit fBit gBit hBit rfl rfl rfl rfl rfl rfl rfl actualTransition

/-- A genuine ordinary-ten return cannot end with either source-second
coefficient required by the later 10→1→2→5→11 exit. This conclusion
uses the same adjacent physical coefficients, not independent bits. -/
theorem same_actual_ten_return_terminal_exclusion
    (z : Nat) (edge : FourStepTenReturn z) :
    ActualColumns (z+4) 1≠7 ∧ ActualColumns (z+4) 1≠16 := by
  obtain ⟨sameEdge,eBit,fBit,gBit,hBit,projection⟩ := actual_last_ten_columns z edge
  have transition := same_actual_ten_return_second_columns z sameEdge
  have projectedTransition : TenSecondTransition (ActualColumns z 1)
      (thirdProjection (ActualColumns z 1) (ActualColumns z 2)
        (carry (ActualColumns z) (ActualWidth z-1-2))
        (carry (ActualColumns (z+1)) (ActualWidth (z+1)-1-2))
        (carry (ActualColumns (z+2)) (ActualWidth (z+2)-1-2))
        (carry (ActualColumns (z+3)) (ActualWidth (z+3)-1-2))).1 := by
    simpa only [projection] using transition
  have yBound : ActualColumns z 2≤18 :=
    (actual_admissible z).2.2.1 2
      (actual_third_room z (actual_ten_time_positive z edge.1))
  have excluded := projection_endpoint_blocked
    (ActualColumns z 1) (ActualColumns z 2)
    (carry (ActualColumns z) (ActualWidth z-1-2))
    (carry (ActualColumns (z+1)) (ActualWidth (z+1)-1-2))
    (carry (ActualColumns (z+2)) (ActualWidth (z+2)-1-2))
    (carry (ActualColumns (z+3)) (ActualWidth (z+3)-1-2))
    yBound eBit fBit gBit hBit projectedTransition
  simpa only [projection] using excluded

/-- Universal in the already supplied earlier return witness. This
does not choose an entry clock, return count, or first-interior event. -/
theorem same_ten_exit_supplied_trace_zero
    (s r a pastCount : Nat) (entry : TenEntrySecond s r)
    (time : s=a+4*pastCount)
    (edges : ∀ j,j<pastCount → FourStepTenReturn (a+4*j)) :
    pastCount=0 ∧ a=s := by
  have zero : pastCount=0 := by
    apply Classical.byContradiction
    intro positiveCount
    have positive : 0<pastCount := by omega
    have index : pastCount-1<pastCount := by omega
    have same : (a+4*(pastCount-1))+4=s := by omega
    have excluded := same_actual_ten_return_terminal_exclusion
      (a+4*(pastCount-1)) (edges (pastCount-1) index)
    obtain ⟨route,vSecond,vInner,xSecond,xInner,ySecond,yInner,source⟩ := entry
    rcases source with seven | sixteen
    · apply excluded.1
      simpa only [same] using seven.1
    · apply excluded.2
      simpa only [same] using sixteen.1
  exact ⟨zero,by omega⟩


/-- One earlier ordinary-ten trace, with its complete canonical history
and every original support clause. The pastCount is distinct from the
retained count of the later eleven returns. The terminal profile is
joined only to the actual final edge; the zero-count entry is retained. -/
def TenTwoPastAt (s r W : Nat) : Prop :=
  ∃ d : Nat → Nat,
    Canonical (orbit 196 s) d (ActualWidth s) ∧
    ActualWidth s=ActualWidth s ∧
    (∀ j,j<ActualWidth s →
      ActualColumns s j=columnSum d (ActualWidth s) j) ∧
    (∀ u,u≤s → ∃ e : Nat → Nat,
      Canonical (orbit 196 u) e (ActualWidth u) ∧
      (∀ j,j<ActualWidth u →
        columnSum e (ActualWidth u) j=ActualColumns u j)) ∧
    (∀ u,u<s →
      ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
      (∀ j,j<ActualWidth (u+1) →
        ActualColumns (u+1) j=nextColumns (ActualColumns u) (ActualWidth u) j)) ∧
    ∃ a pastCount : Nat,
      s=a+4*pastCount ∧ OuterTenEntry a ∧
      (∀ j,j≤pastCount → ActualHead (a+4*j)=10) ∧
      (∀ j,j<pastCount → FourStepTenReturn (a+4*j)) ∧
      ActualWidth s=ActualWidth a+pastCount ∧
      ((∀ u,u<s → ActualHead u≠10) → a=s ∧ pastCount=0) ∧
      (∀ j,j<pastCount →
        TenSecondTransition (ActualColumns (a+4*j) 1)
          (ActualColumns (a+4*(j+1)) 1)) ∧
      (∀ j,j+1<pastCount →
        ActualColumns (a+4*j) 1=4 ∨ ActualColumns (a+4*j) 1=5 ∨
        ActualColumns (a+4*j) 1=13 ∨ ActualColumns (a+4*j) 1=14) ∧
      (∀ j,j+2<pastCount → ThreeReturnThirdData (a+4*j)) ∧
      (∀ j,j+3<pastCount → FourReturnThirdData (a+4*j)) ∧
      (pastCount=0 → a=s ∧ OuterTenEntry s) ∧
      (0<pastCount →
        let z := a+4*(pastCount-1)
        z+4=s ∧ TenLastReturnColumnsAt z ∧
        TenTwoExitColumnsAt (ActualWidth (z+4)) (ActualWidth r) W
          (ActualColumns (z+4)) (ActualColumns ((z+4)+1))
          (ActualColumns ((z+4)+2)) (ActualColumns ((z+4)+3))
          (ActualColumns r) (ActualColumns (r+1))) ∧
      pastCount=0 ∧ a=s ∧ OuterTenEntry s

private theorem actual_ten_two_past
    (s r W : Nat) (entry : TenEntrySecond s r)
    (two : TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))) :
    TenTwoPastAt s r W := by
  obtain ⟨d,canonical,columns⟩ := actual_representation s
  have outer : columnSum d (ActualWidth s) 0=10 := by
    exact (columns 0 canonical.1).trans entry.1.2.1
  have held := same_actual196_outer_ten_temporal_third_descent
    s d (ActualWidth s) canonical outer
  obtain ⟨width,rows,earlier,steps,a,pastCount,time,origin,heads,edges,
    entryWidth,first,transitions,sources,three,four⟩ := held
  have traceZero := same_ten_exit_supplied_trace_zero
    s r a pastCount entry time edges
  have originHere : OuterTenEntry s := by
    simpa only [traceZero.2] using origin
  refine ⟨d,canonical,width,rows,earlier,steps,a,pastCount,time,origin,heads,
    edges,entryWidth,first,transitions,sources,three,four,?_,?_,
    traceZero.1,traceZero.2,originHere⟩
  · intro zero
    have same : a=s := by omega
    refine ⟨same,?_⟩
    simpa only [same] using origin
  · intro positive
    have lastIndex : pastCount-1<pastCount := by omega
    have lastClock : (a+4*(pastCount-1))+4=s := by omega
    have edge := edges (pastCount-1) lastIndex
    refine ⟨lastClock,actual_last_ten_columns (a+4*(pastCount-1)) edge,?_⟩
    simpa only [lastClock] using two

theorem same_ten_two_history
    (r s W L i : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)   :
    (((EntryHistoryData r ∧ TenEntrySecond s r ∧
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
      ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i ∧
      (i=2 ∨ i=4)) ∧
    (i=4 →
      TenFourEventData (ActualWidth s) (ActualWidth r) W
        (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
        (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
        (ActualColumns (r+2)) Q)) ∧
    (i=2 → TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)))) ∧ (i=2 → TenTwoPastAt s r W) := by
  have held := same_ten_two_event r s W L i Q B history entry rows event
  refine ⟨held,?_⟩
  intro atTwo
  exact actual_ten_two_past s r W entry (held.2 atTwo)


/-- Refine the one supplied r/count/i. The four-entry conditional is
retained verbatim; the past ordinary-ten count is separately named. -/
def CountOneTenTwoData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
        TenTwoPastAt s r W)

theorem refine_supplied_count_one_ten_two
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFourData t L W d e g) :
    CountOneTenFourData t L W d e g ∧ CountOneTenTwoData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four⟩ := enriched one
  refine ⟨i,event,fourteen,ten,four,?_⟩
  intro s entry atTwo
  have retained := same_ten_two_history r s W L i
    (columnSum g W) (columnSum e L) (history one).1 entry (interior one).1 event
  exact ⟨retained.1.2 atTwo,retained.2 atTwo⟩

def SelectedTenTwoHistoryData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedTenFourEventData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenTwoData t L W d e g)

theorem refine_supplied_selected_ten_two
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedTenFourEventData t L W d e g) :
    SelectedTenTwoHistoryData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten_two t L W d e g (held.2 outer)).2

theorem first_hit_ten_two_history
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))  :
    (((((IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
      (∀ (W : Nat) (e g : Nat → Nat),
        IncomingEntryProfiledRun t L 3 W d e g →
        Canonical (orbit 196 (t-3)) g W →
        carry (columnSum g W) W=1 → SelectedEntryHistoryData t L W d e g)) ∧
      (∀ (W : Nat) (e g : Nat → Nat),
        IncomingEntryProfiledRun t L 3 W d e g →
        Canonical (orbit 196 (t-3)) g W →
        carry (columnSum g W) W=1 → SelectedFourteenBoundaryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenBoundaryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFourEventData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenTwoHistoryData t L W d e g) := by
  have held := first_hit_ten_four_event t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_supplied_selected_ten_two t L W d e g
    (held.2 W e g old incoming growing)

#print axioms same_ten_two_event
#print axioms same_actual_ten_return_terminal_exclusion
#print axioms same_ten_exit_supplied_trace_zero
#print axioms same_ten_two_history
#print axioms refine_supplied_count_one_ten_two
#print axioms refine_supplied_selected_ten_two
#print axioms first_hit_ten_two_history

end Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
