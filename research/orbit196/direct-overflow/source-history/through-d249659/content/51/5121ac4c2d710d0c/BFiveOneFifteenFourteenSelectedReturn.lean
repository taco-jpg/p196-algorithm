import P196.Direct196Overflow.BFiveOneFifteenFourteenReturn
import P196.Direct196Overflow.BTenThirteenThirteenEighteenImpossible

/-! SOURCE_ONLY_UNCOMPILED. The entire supplied51514 history body is retained
on the same u/v/w witnesses. Only a+b<=1 is appended. Both parents remain
source-only until their own native gates pass. -/
namespace Direct196Overflow.BFiveOneFifteenFourteenSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

def FiveOneFifteenFourteenSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[5,1,15,14] ∧
  12≤n ∧ 6≤t ∧ ∃ (u v w : Nat → Nat) (W a b c f : Nat),
    (
    Canonical (orbit 196 (t-1)) u n ∧
    Admissible n (columnSum u n) ∧
    Canonical (orbit 196 (t-2)) v n ∧
    Admissible n (columnSum v n) ∧
    Canonical (orbit 196 (t-3)) w W ∧
    Admissible W (columnSum w W) ∧
    11≤W ∧
    3≤t-3 ∧
    W+1=n ∧
    nextWidth (columnSum u n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum u n) n i=columnSum d n i) ∧
    carry (columnSum u n) n=0 ∧
    NoOverflow [5,1,15,14] (wordPrefix (columnSum u n) 4) 0 0 ∧
    wordPrefix (columnSum u n) 4=[2,10,17,6] ∧
    carry (columnSum u n) 1=0 ∧
    carry (columnSum u n) (n-1)=1 ∧
    carry (columnSum u n) 2=1 ∧
    carry (columnSum u n) (n-2)=1 ∧
    carry (columnSum u n) 3=1 ∧
    carry (columnSum u n) (n-3)=0 ∧
    carry (columnSum u n) 4=0 ∧
    carry (columnSum u n) (n-4)=1 ∧
    actualState n (columnSum u n) 1=⟨0,0,1,-1,true⟩ ∧
    actualState n (columnSum u n) 2=⟨0,1,1,-1,true⟩ ∧
    actualState n (columnSum u n) 3=⟨0,1,0,-1,true⟩ ∧
    actualState n (columnSum u n) 4=⟨0,0,1,-1,true⟩ ∧
    nextWidth (columnSum v n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum v n) n i=columnSum u n i) ∧
    carry (columnSum v n) n=0 ∧
    NoOverflow [2,10,17,6] (wordPrefix (columnSum v n) 4) 0 0 ∧
    wordPrefix (columnSum v n) 4=[1,5,8,13] ∧
    carry (columnSum v n) 1=0 ∧
    carry (columnSum v n) (n-1)=0 ∧
    carry (columnSum v n) 2=0 ∧
    carry (columnSum v n) (n-2)=0 ∧
    carry (columnSum v n) 3=0 ∧
    carry (columnSum v n) (n-3)=1 ∧
    carry (columnSum v n) 4=1 ∧
    carry (columnSum v n) (n-4)=0 ∧
    actualState n (columnSum v n) 1=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum v n) 2=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum v n) 3=⟨0,0,1,-1,true⟩ ∧
    actualState n (columnSum v n) 4=⟨0,1,0,-1,true⟩ ∧
    nextWidth (columnSum w W) W=n ∧
    (∀ i,i<n → nextColumns (columnSum w W) W i=columnSum v n i) ∧
    carry (columnSum w W) W=1 ∧
    OverflowTail [5,8,13] (segment (columnSum w W) 1 3) 10 1 1 ∧
    a<2 ∧
    b<2 ∧
    c<2 ∧
    f<2 ∧
    (c=0 → b=0 ∧ f=0) ∧
    wordPrefix (columnSum w W) 4=[10,4+9*a,4+9*b,9+9*c] ∧
    carry (columnSum w W) 1=1 ∧
    carry (columnSum w W) (W-1)=a ∧
    carry (columnSum w W) 2=a ∧
    carry (columnSum w W) (W-2)=b ∧
    carry (columnSum w W) 3=b ∧
    carry (columnSum w W) (W-3)=c ∧
    carry (columnSum w W) 4=c ∧
    carry (columnSum w W) (W-4)=f ∧
    SevenColumn.carry (9+9*c) f=c ∧
    actualState W (columnSum w W) 1=⟨1,1,a,Int.ofNat a,true⟩ ∧
    actualState W (columnSum w W) 2=⟨1,a,b,Int.ofNat ((4+9*a+b)%10),true⟩ ∧
    actualState W (columnSum w W) 3=⟨1,b,c,Int.ofNat ((4+9*b+c)%10),true⟩ ∧
    actualState W (columnSum w W) 4=⟨1,c,f,Int.ofNat ((9+9*c+f)%10),true⟩
    ) ∧ a+b≤1

theorem previous_five_one_fifteen_fourteen_selected
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,1,15,14]) :
    FiveOneFifteenFourteenSelectedAt t n d := by
  obtain ⟨currentCan,currentHead,currentRoom,currentClock,u,v,w,W,a,b,c,f,body⟩ :=
    _root_.Direct196Overflow.BFiveOneFifteenFourteenReturn.previous_five_one_fifteen_fourteen
      t n d can head
  have retained := body
  rcases body with ⟨
    _canU,_adU,_canVFixed,_adV,canWFixed,_adW,
    _roomW11,_clockW,_widthW,_nextU,_mapU,_zeroU,
    _noU,_sourceU,_low1U,_far1U,_low2U,_far2U,
    _low3U,_far3U,_low4U,_far4U,_cut1U,_cut2U,
    _cut3U,_cut4U,_nextV,_mapV,_zeroV,_noV,
    _sourceV,_low1V,_far1V,_low2V,_far2V,_low3V,
    _far3V,_low4V,_far4V,_cut1V,_cut2V,_cut3V,
    _cut4V,_nextW,_mapW,_oneW,_tail,abit,
    bbit,cbit,_fbit,coupled,sourceW,_low1W,
    _far1W,_low2W,_far2W,_low3W,_far3W,_low4W,
    _far4W,_backW,_cut1W,_cut2W,_cut3W,_cut4W⟩
  have selected : a+b≤1 := by
    by_cases small : a+b≤1
    · exact small
    have a1 : a=1 := by omega
    have b1 : b=1 := by omega
    have c1 : c=1 := by
      by_cases c0 : c=0
      · have b0 := (coupled c0).1
        omega
      · omega
    have bad : wordPrefix (columnSum w W) 4=[10,13,13,18] := by
      simpa only [a1,b1,c1,Nat.mul_one,Nat.reduceAdd] using sourceW
    exact False.elim
      (_root_.Direct196Overflow.BTenThirteenThirteenEighteenImpossible.actual_ten_thirteen_thirteen_eighteen_impossible (t-3) W w canWFixed bad)
  exact ⟨currentCan,currentHead,currentRoom,currentClock,
    u,v,w,W,a,b,c,f,retained,selected⟩

end Direct196Overflow.BFiveOneFifteenFourteenSelectedReturn

#print axioms Direct196Overflow.BFiveOneFifteenFourteenSelectedReturn.previous_five_one_fifteen_fourteen_selected
#print axioms Direct196Overflow.BFiveOneFifteenFourteenSelectedReturn.FiveOneFifteenFourteenSelectedAt
