import P196.Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
import P196.Direct196Overflow.AZeroNineBalance

/-!
SOURCE_ONLY_UNCOMPILED.
The ten-entry implication is universal over the supplied actual entry and
first-interior witness. The C4 attachment reuses its enriched witness.
The column3 U9/V11 alias is retained until a genuine column4 contradiction.
No local state enumeration or new occurrence premise is used.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary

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

/-- Only the flat chain and the actual S balance are used here. -/
private theorem second_column_modes
    {v x y s vl vb xl xb yl yb sl sb sh sd sdNext : Nat}
    (vc : FlatCell v 0 0 vl vb x)
    (xc : FlatCell x 1 1 xl xb y)
    (yc : FlatCell y 1 1 yl yb s)
    (sc : GrowCell s 0 sh sd sl sb sdNext 9)
    (balance : sd=7+sh) :
    (v=7 ∧ x=14 ∧ y=10 ∧ s=2 ∧
      vl=0 ∧ vb=0 ∧ xl=1 ∧ xb=1 ∧ yl=1 ∧ yb=1 ∧ sl=0) ∨
    (v=8 ∧ x=17 ∧ y=15 ∧ s=11 ∧
      vl=0 ∧ vb=1 ∧ xl=1 ∧ xb=0 ∧ yl=1 ∧ yb=0 ∧ sl=1) := by
  rcases vc with ⟨va,vlb,vhb,vln,vbn,vq,vr,ve⟩
  rcases xc with ⟨xa,xlb,xhb,xln,xbn,xq,xr,xe⟩
  rcases yc with ⟨ya,ylb,yhb,yln,ybn,yq,yr,ye⟩
  rcases sc with ⟨sa,slb,shb,sln,sbn,sq,sr,ds,se⟩
  have smode : (s=2 ∧ sh=0 ∧ sl=0) ∨ (s=11 ∧ sh=1 ∧ sl=1) := by omega
  rcases smode with small | large
  · left
    omega
  · right
    omega

private theorem third_from_seven
    {v x y s vl vb xl xb yl yb sl sb sh sd sdNext : Nat}
    (vc : FlatCell v 0 0 vl vb x)
    (xc : FlatCell x 1 1 xl xb y)
    (yc : FlatCell y 1 1 yl yb s)
    (sc : GrowCell s 0 sh sd sl sb sdNext 9)
    (balance : sd=2+sh) :
    (v=8 ∨ v=9) ∧ vl=0 ∧ vb=0 ∧ xb=0 := by
  rcases vc with ⟨va,vlb,vhb,vln,vbn,vq,vr,ve⟩
  rcases xc with ⟨xa,xlb,xhb,xln,xbn,xq,xr,xe⟩
  rcases yc with ⟨ya,ylb,yhb,yln,ybn,yq,yr,ye⟩
  rcases sc with ⟨sa,slb,shb,sln,sbn,sq,sr,ds,se⟩
  have smode : s=7 ∨ s=16 := by omega
  rcases smode with small | large <;> omega

/-- The second arm is the genuine U9/V11 coefficient9 alias.
It has not been discarded by a range assumption. -/
private theorem third_from_eight
    {v x y s vl vb xl xb yl yb sl sb sh sd sdNext : Nat}
    (vc : FlatCell v 0 1 vl vb x)
    (xc : FlatCell x 1 0 xl xb y)
    (yc : FlatCell y 1 0 yl yb s)
    (sc : GrowCell s 1 sh sd sl sb sdNext 9)
    (balance : sd+1=2+sh) :
    (v=10 ∧ x=1 ∧ y=3 ∧ s=7 ∧
      vl=1 ∧ vb=1 ∧ xl=0 ∧ xb=0 ∧ yl=0 ∧ yb=0 ∧ sl=0) ∨
    (v=11 ∧ x=3 ∧ y=7 ∧ s=16 ∧
      vl=1 ∧ vb=1 ∧ xl=0 ∧ xb=0 ∧ yl=0 ∧ yb=1 ∧ sl=1) := by
  rcases vc with ⟨va,vlb,vhb,vln,vbn,vq,vr,ve⟩
  rcases xc with ⟨xa,xlb,xhb,xln,xbn,xq,xr,xe⟩
  rcases yc with ⟨ya,ylb,yhb,yln,ybn,yq,yr,ye⟩
  rcases sc with ⟨sa,slb,shb,sln,sbn,sq,sr,ds,se⟩
  have smode : s=7 ∨ s=16 := by omega
  rcases smode with small | large
  · left
    omega
  · right
    omega

private theorem fourth_from_ten
    {v x y s vl vb xl xb yl yb sl sb sh sd sdNext : Nat}
    (vc : FlatCell v 1 1 vl vb x)
    (xc : FlatCell x 0 0 xl xb y)
    (yc : FlatCell y 0 0 yl yb s)
    (sc : GrowCell s 0 sh sd sl sb sdNext 9)
    (balance : sd=7+sh) :
    (v=9 ∨ v=10) ∧ vl=1 ∧ vb=1 ∧ xb=1 := by
  rcases vc with ⟨va,vlb,vhb,vln,vbn,vq,vr,ve⟩
  rcases xc with ⟨xa,xlb,xhb,xln,xbn,xq,xr,xe⟩
  rcases yc with ⟨ya,ylb,yhb,yln,ybn,yq,yr,ye⟩
  rcases sc with ⟨sa,slb,shb,sln,sbn,sq,sr,ds,se⟩
  have smode : s=2 ∨ s=11 := by omega
  rcases smode with small | large <;> omega

private theorem grow_eleven_alias
    {a lo hi delay loNext hiNext delayNext : Nat}
    (cell : GrowCell a lo hi delay loNext hiNext delayNext 11)
    (balance : delay+lo=1+hi) :
    a=9 ∧ lo=0 ∧ hi=1 ∧ loNext=0 ∧ hiNext=1 ∧ delayNext=0 := by
  rcases cell with ⟨ab,lb,hb,lnb,hnb,lq,hq,de,em⟩
  omega

private theorem large_delay_zero_trap
    {a lo hi delay loNext hiNext delayNext v vl vb x xlo xl xb y : Nat}
    (uc : GrowCell a lo hi delay loNext hiNext delayNext v)
    (vc : FlatCell v 0 0 vl vb x)
    (xc : FlatCell x xlo 0 xl xb y)
    (large : 7≤delay) : False := by
  rcases uc with ⟨ua,ul,uh,uln,uhn,uq,ur,ud,ue⟩
  rcases vc with ⟨va,vlb,vhb,vln,vbn,vq,vr,ve⟩
  rcases xc with ⟨xa,xlb,xhb,xln,xbn,xq,xr,xe⟩
  omega

private theorem eleven_alias_next_trap
    {a lo hi loNext hiNext delayNext v vl vb x xl xb y yl yb s : Nat}
    (uc : GrowCell a lo hi 0 loNext hiNext delayNext v)
    (vc : FlatCell v 1 1 vl vb x)
    (xc : FlatCell x 0 0 xl xb y)
    (yc : FlatCell y 0 1 yl yb s) : False := by
  have remainder := Nat.mod_lt (a+lo) (by decide : 0<10)
  rcases uc with ⟨ua,ul,uh,uln,uhn,uq,ur,ud,ue⟩
  rcases vc with ⟨va,vlb,vhb,vln,vbn,vq,vr,ve⟩
  rcases xc with ⟨xa,xlb,xhb,xln,xbn,xq,xr,xe⟩
  rcases yc with ⟨ya,ylb,yhb,yln,ybn,yq,yr,ye⟩
  omega

/- Exact Root terminal-trap declarations from 6cb9ef4df0165f612ea76734673e44ab11fa8e0a. -/
theorem scalar_small_delay_trap
    (a low delay v vInside x xInside : Nat)
    (small : delay ≤ 2)
    (emitted : v = (a + low) % 10 + delay)
    (vBit : vInside ≤ 1) (vReflect : (v + vInside) / 10 = 1)
    (flatOutput : x = (v + 1) % 10 + (v + vInside) % 10)
    (xBit : xInside ≤ 1) (xReflect : (x + xInside) / 10 = 1) :
    False := by
  have remainder := Nat.mod_lt (a + low) (by decide : 0 < 10)
  omega

/-- Original full physical maps at the same index. No finite-width model,
new orbit occurrence, center convention, or alternate carry is introduced. -/
theorem physical_small_delay_trap
    (U V X : Nat → Nat) (N K i : Nat)
    (uAd : Admissible N U) (vAd : Admissible K V) (xAd : Admissible K X)
    (width : N + 1 = K)
    (growing : carry U N = 1) (flat : carry V K = 0)
    (uv : ∀ j, j < K → nextColumns U N j = V j)
    (vx : ∀ j, j < K → nextColumns V K j = X j)
    (room : i < N)
    (small : extended U N (N - i) ≤ 2)
    (vLow : carry V i = 1)
    (vHigh : carry V (K - i) = 1)
    (xHigh : carry X (K - i) = 1) :
    False := by
  have inside : i < K := by omega
  have ve := folded_emission_overflow U N i room growing
  rw [uv i inside] at ve
  have xe := folded_emission_no_overflow V K i inside vAd.2.2.2.1 flat
  rw [vx i inside, vLow] at xe
  have vq := (folded_carry_transition V K i inside vAd.2.2.2.1).2
  have xq := (folded_carry_transition X K i inside xAd.2.2.2.1).2
  rw [vHigh] at vq
  rw [xHigh] at xq
  have vb := carry_bounded V K vAd.2.2.1 (K - 1 - i) (by omega)
  have xb := carry_bounded X K xAd.2.2.1 (K - 1 - i) (by omega)
  exact scalar_small_delay_trap (U i) (carry U i) (extended U N (N - i))
    (V i) (carry V (K - 1 - i)) (X i) (carry X (K - 1 - i))
    small ve vb vq.symm xe xb xq.symm

#print axioms scalar_small_delay_trap
#print axioms physical_small_delay_trap


/-- A physical three-column prefix obstruction. All cuts below are extracted
from the supplied rows. The source7/source16 alternatives are both retained. -/
theorem ten_prefix_nine_impossible
    (N K W : Nat) (U V X Y S P : Nat → Nat)
    (uAd : Admissible N U) (vAd : Admissible K V)
    (xAd : Admissible K X) (yAd : Admissible K Y) (sAd : Admissible K S)
    (width : N+1=K) (nextWidth : K+1=W) (room : 5<N)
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
    (pTwo : P 2=9) (pThree : P 3=9) (pFour : P 4=9) : False := by
  have uc := fun (j : Nat) (hj : j<N) =>
    actual_grow_cell U N j (V j) uAd hj uGrowing (uv j (by omega))
  have vc := fun (j : Nat) (hj : j<K) =>
    actual_flat_cell V K j (X j) vAd hj vFlat (vx j hj)
  have xc := fun (j : Nat) (hj : j<K) =>
    actual_flat_cell X K j (Y j) xAd hj xFlat (xy j hj)
  have yc := fun (j : Nat) (hj : j<K) =>
    actual_flat_cell Y K j (S j) yAd hj yFlat (ys j hj)
  have sc := fun (j : Nat) (hj : j<K) =>
    actual_grow_cell S K j (P j) sAd hj sGrowing (sp j (by omega))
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
  have uc2 := uc 2 (by omega)
  have vc2 := vc 2 (by omega)
  have xc2 := xc 2 (by omega)
  have yc2 := yc 2 (by omega)
  have sc2 := sc 2 (by omega)
  rw [vLow2,vHigh2] at vc2
  rw [xLow2,xHigh2] at xc2
  rw [yLow2,yHigh2] at yc2
  rw [sLow2,pTwo] at sc2
  have second := second_column_modes vc2 xc2 yc2 sc2 sBalance2
  have sAdvance2 := grow_balance sc2 7 (by omega) (by omega) (by omega)
  have sBalance3 : extended S K (K-3)+carry S 3=2+carry S (K-3) := by
    have joined := sAdvance2.2
    omega
  have uc3 := uc 3 (by omega)
  have vc3 := vc 3 (by omega)
  have xc3 := xc 3 (by omega)
  have yc3 := yc 3 (by omega)
  have sc3 := sc 3 (by omega)
  rw [pThree] at sc3
  have uc4 := uc 4 (by omega)
  have vc4 := vc 4 (by omega)
  have xc4 := xc 4 (by omega)
  have yc4 := yc 4 (by omega)
  have sc4 := sc 4 (by omega)
  rw [pFour] at sc4
  rcases second with seven | eight
  · obtain ⟨v2,x2,y2,s2,vl3,vb3,xl3,xb3,yl3,yb3,sl3⟩ := seven
    have uAdvance2 := grow_balance uc2 7 uBalance2 (by omega) (by omega)
    have uBalance3 : extended U N (N-3)+carry U 3=0+carry U (N-3) := by
      have joined := uAdvance2.2
      omega
    rw [vl3,vb3] at vc3
    rw [xl3,xb3] at xc3
    rw [yl3,yb3] at yc3
    rw [sl3] at sc3
    have third := third_from_seven vc3 xc3 yc3 sc3 (by omega)
    obtain ⟨v3,vl4,vb4,xb4⟩ := third
    have uAdvance3 := grow_balance uc3 0 uBalance3 (by omega) (by omega)
    have large : 7≤extended U N (N-4) := by
      have joined := uAdvance3.2
      have bit := uc4.loBound
      omega
    rw [vl4,vb4] at vc4
    rw [xb4] at xc4
    exact large_delay_zero_trap uc4 vc4 xc4 large
  · obtain ⟨v2,x2,y2,s2,vl3,vb3,xl3,xb3,yl3,yb3,sl3⟩ := eight
    have uAdvance2 := grow_balance uc2 7 uBalance2 (by omega) (by omega)
    have uBalance3 : extended U N (N-3)+carry U 3=1+carry U (N-3) := by
      have joined := uAdvance2.2
      omega
    rw [vl3,vb3] at vc3
    rw [xl3,xb3] at xc3
    rw [yl3,yb3] at yc3
    rw [sl3] at sc3
    have third := third_from_eight vc3 xc3 yc3 sc3 (by omega)
    rcases third with ten | eleven
    · obtain ⟨v3,x3,y3,s3,vl4,vb4,xl4,xb4,yl4,yb4,sl4⟩ := ten
      have uAdvance3 := grow_balance uc3 1 uBalance3 (by omega) (by omega)
      have uBalance4 : extended U N (N-4)+carry U 4=9+carry U (N-4) := by
        have joined := uAdvance3.2
        omega
      have sAdvance3 := grow_balance sc3 2 (by omega) (by omega) (by omega)
      have sBalance4 : extended S K (K-4)=7+carry S (K-4) := by
        have joined := sAdvance3.2
        omega
      rw [vl4,vb4] at vc4
      rw [xl4,xb4] at xc4
      rw [yl4,yb4] at yc4
      rw [sl4] at sc4
      have fourth := fourth_from_ten vc4 xc4 yc4 sc4 sBalance4
      obtain ⟨v4,vl5,vb5,xb5⟩ := fourth
      have uAdvance4 := grow_balance uc4 9 uBalance4 (by omega) (by omega)
      have small : extended U N (N-5)≤2 := by
        have joined := uAdvance4.2
        have bit := uc4.hiNextBound
        omega
      exact physical_small_delay_trap U V X N K 5 uAd vAd xAd
        width uGrowing vFlat uv vx room small vl5 vb5 xb5
    · obtain ⟨v3,x3,y3,s3,vl4,vb4,xl4,xb4,yl4,yb4,sl4⟩ := eleven
      have aliasCell : GrowCell (U 3) (carry U 3) (carry U (N-3))
          (extended U N (N-3)) (carry U 4) (carry U (N-4))
          (extended U N (N-4)) 11 := by
        simpa only [v3] using uc3
      obtain ⟨u3,ul3,uh3,ul4,uh4,ud4⟩ := grow_eleven_alias aliasCell uBalance3
      rw [ud4] at uc4
      rw [vl4,vb4] at vc4
      rw [xl4,xb4] at xc4
      rw [yl4,yb4] at yc4
      exact eleven_alias_next_trap uc4 vc4 xc4 yc4

/-- This theorem is universal over the supplied actual entry and supplied
first-interior witness. It performs no existential selection. -/
theorem same_ten_first_event
    (r s W L i : Nat) (Q B : Nat → Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i) :
    EntryHistoryData r ∧ TenEntrySecond s r ∧
    ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
    ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i ∧
    (i=2 ∨ i=4) := by
  refine ⟨history,entry,rows,event,?_⟩
  have lower := event.1
  have even := event.2.2.2.1
  by_cases early : i≤4
  · omega
  · have late : 6≤i := by omega
    obtain ⟨route,vSecond,vInner,xSecond,xInner,ySecond,yInner,source⟩ := entry
    obtain ⟨time,uHead,vHead,xHead,yHead,sHead,uGrowing,vFlat,xFlat,yFlat,
      vOuter,xOuter,yOuter,width⟩ := route
    obtain ⟨sAd,pAd,rAd,qAd,bAd,kWidth,wWidth,sGrowing,pFlat,rFlat,qGrowing,
      bFlat,sp,mapP,mapR,mapQ,sZero,sOne,pZero,pOne,rZero,rOne,qZero,qOne,
      pOuter,rOuter,guards,nonlow,restrictions⟩ := rows
    have center := event.2.2.1
    have prefix := event.2.2.2.2.1
    have room : 5<ActualWidth s := by omega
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
    have pTwo := (prefix 2 (by omega) (by omega)).1
    have pThree := (prefix 3 (by omega) (by omega)).1
    have pFour := (prefix 4 (by omega) (by omega)).1
    exact False.elim (ten_prefix_nine_impossible
      (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
      uAd vAd xAd yAd sAd width.symm kWidth room
      uGrowing vFlat xFlat yFlat sGrowing uv vx xy ys sp
      vHead xHead yHead sZero vSecond xSecond ySecond sOne
      vInner xInner yInner suppliedSource pTwo pThree pFour)

/-- The original r/count/rows/history are retained. One enriched C4 witness
supplies both entry implications, so no new first-interior selector is used. -/
def CountOneTenData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
      ∀ s,TenEntrySecond s r → i=2 ∨ i=4)

theorem refine_supplied_count_one_ten
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneFourteenData t L W d e g) :
    CountOneFourteenData t L W d e g ∧ CountOneTenData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen⟩ := enriched one
  refine ⟨i,event,fourteen,?_⟩
  intro s entry
  have retained := same_ten_first_event r s W L i
    (columnSum g W) (columnSum e L) (history one).1 entry (interior one).1 event
  exact retained.2.2.2.2

def SelectedTenBoundaryData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedFourteenBoundaryData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenData t L W d e g)

theorem refine_supplied_selected_ten
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedFourteenBoundaryData t L W d e g) :
    SelectedTenBoundaryData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten t L W d e g (held.2 outer)).2

theorem first_hit_ten_boundary
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    (((IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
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
      carry (columnSum g W) W=1 → SelectedTenBoundaryData t L W d e g) := by
  have held := first_hit_fourteen_boundary t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_supplied_selected_ten t L W d e g
    (held.2 W e g old incoming growing)

#print axioms ten_prefix_nine_impossible
#print axioms same_ten_first_event
#print axioms refine_supplied_count_one_ten
#print axioms refine_supplied_selected_ten
#print axioms first_hit_ten_boundary

end Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary
