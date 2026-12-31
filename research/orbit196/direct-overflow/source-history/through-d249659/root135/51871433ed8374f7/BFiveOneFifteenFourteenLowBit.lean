import Lean
import P196.Direct196Overflow.BFiveOneFifteenFourteenSelectedReturn
import P196.Direct196Overflow.BFiveOneFifteenFourteenFifth
import P196.Direct196Overflow.BTenThirteenFourNineZeroImpossible

/-! SOURCE_ONLY_UNCOMPILED.
The complete selected51514 body, including a+b<=1, is retained on the
same u/v/w witnesses. The new zero-output exclusion adds only a<=c.
The first fifth-cell lemma is directly reused from its pending parent;
no distinct inner existential histories are silently identified.
-/
namespace Direct196Overflow.BFiveOneFifteenFourteenLowBit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open SevenColumn (NoOverflow OverflowTail lowDigit)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "retained51514Fifth[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BFiveOneFifteenFourteenFifth
  let space := `Direct196Overflow.BFiveOneFifteenFourteenFifth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted51514LowBitTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted51514LowBitPrefix[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneLowFourStepMode
  let space := `Actual196BSecondNongrowingRootOneLowFourStepMode
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

def FiveOneFifteenFourteenLowBitAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 4=[5,1,15,14] ∧
  12≤n ∧ 6≤t ∧ ∃ (u v w : Nat → Nat) (W a b c f : Nat),
    ((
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
    ) ∧ a+b≤1) ∧ a≤c

theorem previous_five_one_fifteen_fourteen_low_bit
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,1,15,14]) :
    FiveOneFifteenFourteenLowBitAt t n d := by
  have history := _root_.Direct196Overflow.BFiveOneFifteenFourteenSelectedReturn.previous_five_one_fifteen_fourteen_selected
    t n d can head
  rcases history with ⟨_can,_head,room,clock,u,v,w,W,a,b,c,f,original⟩
  refine ⟨can,head,room,clock,u,v,w,W,a,b,c,f,original,?_⟩
  rcases original with ⟨retained,_sumBound⟩
  rcases retained with ⟨
    _canU,_adU,_canVFixed,adV,canWFixed,adW,
    roomW11,_clockW,_widthW,_nextU,_mapU,_zeroU,
    _noU,_sourceU,_low1U,_far1U,_low2U,_far2U,
    _low3U,_far3U,_low4U,_far4U,_cut1U,_cut2U,
    _cut3U,_cut4U,_nextV,_mapV,_zeroV,_noV,
    _sourceV,_low1V,_far1V,_low2V,_far2V,_low3V,
    _far3V,_low4V,far4V,_cut1V,_cut2V,_cut3V,
    _cut4V,_nextW,mapW,oneW,_tail,abit,
    _bbit,cbit,fbit,coupled,sourceW,_low1W,
    _far1W,_low2W,_far2W,_low3W,_far3W,low4W,
    far4W,_backW,_cut1W,_cut2W,_cut3W,_cut4W⟩
  by_cases selected : a≤c
  · exact selected
  have aone : a=1 := by omega
  have czero : c=0 := by omega
  obtain ⟨bzero,fzero⟩ := coupled czero
  have q0 : columnSum w W 0=10 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) sourceW
  have q1 : columnSum w W 1=4+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) sourceW
  have q2 : columnSum w W 2=4+9*b :=
    congrArg (fun xs : List Nat => xs.getD 2 0) sourceW
  have q3 : columnSum w W 3=9+9*c :=
    congrArg (fun xs : List Nat => xs.getD 3 0) sourceW
  have reverseW := (folded_carry_transition (columnSum w W) W 4
    (by omega) adW.2.2.2.1).2
  rw [show W-1-4=W-5 by omega,far4W] at reverseW
  have reverseV := (folded_carry_transition (columnSum v n) n 4
    (by omega) adV.2.2.2.1).2
  rw [show n-1-4=n-5 by omega,far4V] at reverseV
  have boundV : columnSum v n 4≤9 := by omega
  have emissionW := accepted51514LowBitTen[growing_emission]
    (columnSum w W) W 4 adW (by omega) (by omega) oneW
  change nextColumns (columnSum w W) W 4 =
    (columnSum w W 4+carry (columnSum w W) 4)%10+
    (columnSum w W 3+carry (columnSum w W) (W-4))%10 at emissionW
  rw [mapW 4 (by omega),low4W,far4W,q3] at emissionW
  have choices := retained51514Fifth[oldest_fifth_choices]
    (columnSum w W 4) c f (carry (columnSum w W) (W-5)) (columnSum v n 4)
    (adW.2.2.1 4 (by omega)) cbit fbit (fun h => (coupled h).2)
    reverseW emissionW boundV
  have q4 : columnSum w W 4=0 := by
    rcases choices with ⟨_nine,shape⟩ | ⟨one,_rest⟩
    · omega
    · omega
  have bad : wordPrefix (columnSum w W) 5=[10,13,4,9,0] := by
    rw [accepted51514LowBitPrefix[prefix_five],q0,q1,q2,q3,q4,aone,bzero,czero]
  exact False.elim
    (_root_.Direct196Overflow.BTenThirteenFourNineZeroImpossible.actual_ten_thirteen_four_nine_zero_impossible
      (t-3) W w canWFixed bad)

end Direct196Overflow.BFiveOneFifteenFourteenLowBit

#print axioms Direct196Overflow.BFiveOneFifteenFourteenLowBit.previous_five_one_fifteen_fourteen_low_bit
#print axioms Direct196Overflow.BFiveOneFifteenFourteenLowBit.FiveOneFifteenFourteenLowBitAt
