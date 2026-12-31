import P196.Direct196Overflow.BFifteenEightFamilyReturn
import P196.Direct196Overflow.BSixteenSevenZero
import P196.Direct196Overflow.BSixteenSixteenReturn

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete accepted fifteen-eight parent and extend its SAME
seven-fourteen row and SAME sixteen-family source. The first older bit is
forced to one by the public1670 endpoint; complete1616 history is attached
to that unchanged source. The new current clock is at least six. The older
third bit one implies current width at least seven; the bit-zero width-six
case and all inherited fourth/corner alternatives remain present.
Copied predicate fields receive zero new mathematical credit.
-/
namespace Direct196Overflow.BFifteenEightSixteenSixteenReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BFifteenEightFamilyReturn
  (SevenFourteenSevenEarlierAt FifteenEightFamilyEarlierAt)
open _root_.Direct196Overflow.BSixteenSixteenReturn (SixteenSixteenEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The complete old tuple and new1616 history use the SAME r/R/u/v/w/l/c. -/
def SevenFourteenSevenSixteenAt (t n : Nat) (d : Nat → Nat) : Prop :=
  SevenFourteenSevenEarlierAt t n d ∧ 5≤t ∧
  ∃ (r : Nat → Nat) (R u v w l c : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧
    u<2 ∧ v<2 ∧ w<2 ∧ l<2 ∧ c<2 ∧ v≤u ∧ v≤w ∧
    wordPrefix (columnSum r R) 3=[16,7+9*u,9*v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=u ∧
    carry (columnSum r R) 2=u ∧ carry (columnSum r R) (R-2)=v ∧
    carry (columnSum r R) 3=v ∧ carry (columnSum r R) (R-3)=w ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (9*v) w=v ∧
    l=SevenColumn.carry (columnSum r R 3) v ∧
    SevenColumn.carry (columnSum r R 3) c=w ∧
    columnSum d n 3=(columnSum r R 3+v)%10+(9*v+w)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,u,Int.ofNat (6+u),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,u,v,Int.ofNat ((7+9*u+v)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,v,w,Int.ofNat ((9*v+w)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [14,7,columnSum d n 3] (segment (columnSum r R) 1 3) 16 1 1 ∧
    (R=5 → v=0 ∧ w=u ∧ columnSum r R 3=7+9*u) ∧
    (R=6 → w=v ∧ columnSum r R 3=9*v)) ∧
    u=1 ∧ SixteenSixteenEarlierAt (t-1) R v r ∧ (v=1 → 7≤n)

private theorem strengthen_seven_fourteen_seven
    (t n : Nat) (d : Nat → Nat)
    (h : SevenFourteenSevenEarlierAt t n d) :
    SevenFourteenSevenSixteenAt t n d := by
  refine ⟨h, ?_⟩
  rcases h with ⟨_can,_head,_room,_clock,r,R,u,v,w,l,c,
    canR,adR,roomR,clockR,width,next,mapR,one,
    ubit,vbit,wbit,lbit,cbit,order,backOrder,source,
    low1,far1,low2,far2,low3,far3,low4,far4,
    back,forward,reverse,emission,cut1,cut2,cut3,cut4,trace,
    fiveCorner,sixCorner⟩
  have uOne : u=1 :=
    _root_.Direct196Overflow.BSixteenSevenZero.actual_sixteen_seven_family_first_bit_one
      (t-1) R u v r roomR ubit order canR source
  have refined : wordPrefix (columnSum r R) 3=[16,16,9*v] := by
    simpa only [uOne,Nat.mul_one,Nat.reduceAdd] using source
  have incoming :=
    _root_.Direct196Overflow.BSixteenSixteenReturn.previous_sixteen_sixteen_zero_or_nine
      (t-1) R v r vbit roomR canR refined
  have olderClock : 4≤t-1 := incoming.2.2.2.2.1
  have highWidth : v=1 → 7≤n := by
    intro vOne
    have wide : 6≤R := incoming.2.2.2.2.2.1 vOne
    omega
  exact ⟨by omega,r,R,u,v,w,l,c,
    ⟨canR,adR,roomR,clockR,width,next,mapR,one,
      ubit,vbit,wbit,lbit,cbit,order,backOrder,source,
      low1,far1,low2,far2,low3,far3,low4,far4,
      back,forward,reverse,emission,cut1,cut2,cut3,cut4,trace,
      fiveCorner,sixCorner⟩,
    uOne,incoming,highWidth⟩

/-- The old parent is a literal conjunct. Its SAME outer r/R/l/c is retained,
with the strengthened seven-fourteen history appended to that exact row. -/
def FifteenEightSixteenSixteenAt
    (t n a j : Nat) (d : Nat → Nat) : Prop :=
  FifteenEightFamilyEarlierAt t n a j d ∧ 6≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    6≤R ∧ 4≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    wordPrefix (columnSum r R) 3=[7,14,7] ∧ l<2 ∧ c<2 ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=0 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 0 ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧
    columnSum d n 3=(columnSum r R 3)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩ ∧
    NoOverflow [15,8,15,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    SevenFourteenSevenEarlierAt (t-1) R r) ∧
    SevenFourteenSevenSixteenAt (t-1) R r

theorem strengthen_same_fifteen_eight_family
    (t n a j : Nat) (d : Nat → Nat)
    (h : FifteenEightFamilyEarlierAt t n a j d) :
    FifteenEightSixteenSixteenAt t n a j d := by
  refine ⟨h, ?_⟩
  rcases h with ⟨_abit,_jbit,_can,_head,_a0,_j1,_room,_clock,
    r,R,l,c,canR,adR,roomR,clockR,width,next,mapR,zero,source,lbit,cbit,
    low1,far1,low2,far2,low3,far3,low4,far4,
    forward,reverse,emission,cut1,cut2,cut3,cut4,trace,older⟩
  have extended := strengthen_seven_fourteen_seven (t-1) R r older
  have olderClock : 5≤t-1 := extended.2.1
  exact ⟨by omega,r,R,l,c,
    ⟨canR,adR,roomR,clockR,width,next,mapR,zero,source,lbit,cbit,
      low1,far1,low2,far2,low3,far3,low4,far4,
      forward,reverse,emission,cut1,cut2,cut3,cut4,trace,older⟩,
    extended⟩

theorem previous_fifteen_eight_sixteen_sixteen
    (t n a j : Nat) (d : Nat → Nat) (abit : a<2) (jbit : j<2)
    (room : 5≤n) (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[15,8+9*a,6+9*j]) :
    FifteenEightSixteenSixteenAt t n a j d := by
  exact strengthen_same_fifteen_eight_family t n a j d
    (_root_.Direct196Overflow.BFifteenEightFamilyReturn.previous_fifteen_eight_family
      t n a j d abit jbit room can head)

end Direct196Overflow.BFifteenEightSixteenSixteenReturn

#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.strengthen_same_fifteen_eight_family
#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.previous_fifteen_eight_sixteen_sixteen
#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.SevenFourteenSevenSixteenAt
#print axioms Direct196Overflow.BFifteenEightSixteenSixteenReturn.FifteenEightSixteenSixteenAt
