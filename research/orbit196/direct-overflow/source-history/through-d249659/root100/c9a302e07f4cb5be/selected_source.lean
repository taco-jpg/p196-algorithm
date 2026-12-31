import Lean
import P196.Direct196Overflow.BSixNineEdgeReturn
import P196.Direct196Overflow.BEightNineFourFourteenImpossible

/-!
SOURCE_ONLY_UNCOMPILED. A supplied6911/6912 return is strengthened without
selecting any row again. All four original existential tuples, own widths,
clocks, full maps, modes, carries and prior cuts remain literal under the
recorded definition inverse. The SAME894 predecessor of a16189fourth9 row
has fourth9, low4=0 and far4=1. Both raw neutral-nine choices9/14 are kept
until the new actual89414 exclusion removes14 on that very predecessor.
Nothing here asserts that the remaining894fourth9 row is nongrowing.
Three accepted15129 utilities are direct official private-name references.
-/
namespace Direct196Overflow.BSixNineEdgeFourthReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent107.FoldedTransducer
open Actual196FourteenSourceEighteenZeroReturn (prefix_four)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open Lean in
macro "accepted894FourteenNgCell" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.NgCell))

open Lean in
macro "accepted894FourteenNgCellLemma" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.ng_cell))

open Lean in
macro "accepted894FourteenNongrowingNextCut" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn
    `Direct196Overflow.BFifteenTwelveNineReturn.nongrowing_next_cut))

private theorem zero_one_nine_choices
    (x a b : Nat) (cell : accepted894FourteenNgCell x 0 1 9 a b) :
    (x=9 ∧ a=0 ∧ b=1) ∨ (x=14 ∧ a=1 ∧ b=1) := by
  obtain ⟨_hx,ha,_hb,_low,_high,_balance⟩ := cell
  rcases (show a=0 ∨ a=1 by omega) with rfl | rfl
  · left
    refine ⟨?_,rfl,?_⟩ <;> omega
  · right
    refine ⟨?_,rfl,?_⟩ <;> omega

def SixteenEighteenFourthAt (t n z : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[16,18,9*z] ∧
  z<2 ∧ 5≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 5≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[8,9,4*z] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=0 ∧
    carry (columnSum r R) 2=0 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=z ∧
    actualState R (columnSum r R) 1=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,0,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,z,-1,true⟩ ∧
    (z=1 → columnSum d n 3=9 →
      wordPrefix (columnSum r R) 4=[8,9,4,9] ∧
      carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
      actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩)

def SevenSixteenEightFourthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[7,16,8] ∧
  8≤n ∧ 5≤t ∧ 9≤columnSum d n 3 ∧ columnSum d n 3≤18 ∧
  (columnSum d n 3=9 → 9≤n) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    7≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ wordPrefix (columnSum r R) 3=[16,18,9] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    columnSum r R 3≤9 ∧
    (columnSum r R 3=9 ↔ columnSum d n 3=9) ∧
    columnSum d n 3=(columnSum r R 3+1)%10+9 ∧
    actualState R (columnSum r R) 1=⟨1,1,1,7,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,0,8,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,0,9,true⟩ ∧
    SixteenEighteenFourthAt (t-1) R 1 r

def FifteenTwelveEdgeFourthAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[15,12,17+v] ∧
  v<2 ∧ 8≤n ∧ 6≤t ∧ (v=0 → 9≤n ∧ columnSum d n 3=18) ∧
  ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 8≤R ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧ wordPrefix (columnSum r R) 3=[7,16,8] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=0 ∧
    carry (columnSum r R) 3=0 ∧ carry (columnSum r R) (R-3)=v ∧
    (v=0 → columnSum r R 3=9 ∧ carry (columnSum r R) (R-4)=0) ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,0,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,0,v,-1,true⟩ ∧
    SevenSixteenEightFourthAt (t-1) R r

def SixNineEdgeFourthAt (t n v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[6,9,11+v] ∧
  v<2 ∧ 9≤n ∧ 7≤t ∧ (v=0 → 10≤n ∧ columnSum d n 3=17) ∧
  (v=1 → 8≤columnSum d n 3) ∧ ∃ (r : Nat → Nat) (R : Nat),
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    8≤R ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ ∃ f : Nat,f<2 ∧
    wordPrefix (columnSum r R) 3=[15,12,17+v] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=f ∧
    SevenColumn.carry (17+v) f=1 ∧
    (v=0 → columnSum r R 3=18 ∧ f=1) ∧
    actualState R (columnSum r R) 1=⟨1,1,1,6,true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,1,1,3,true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,1,f,Int.ofNat ((17+v+f)%10),true⟩ ∧
    FifteenTwelveEdgeFourthAt (t-1) R v r

private theorem strengthen_sixteen
    (t n z : Nat) (d : Nat → Nat)
    (old : BFifteenTwelveNineReturn.SixteenEighteenEarlierAt t n z d) :
    SixteenEighteenFourthAt t n z d := by
  obtain ⟨can,head,zbit,room,clock,r,R,canR,adR,widthR,roomR,next,mapR,
    zero,source,low1,far1,low2,far2,low3,far3,cut1,cut2,cut3⟩ := old
  have added : z=1 → columnSum d n 3=9 →
      wordPrefix (columnSum r R) 4=[8,9,4,9] ∧
      carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1 ∧
      actualState R (columnSum r R) 4=⟨0,0,1,-1,true⟩ := by
    intro z1 currentNine
    let q := columnSum r R
    have fixedHead : wordPrefix q 3=[8,9,4] := by
      simpa only [z1,Nat.mul_one] using source
    have q0 : q 0=8 := congrArg (fun xs : List Nat => xs.getD 0 0) fixedHead
    have q1 : q 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) fixedHead
    have q2 : q 2=4 := congrArg (fun xs : List Nat => xs.getD 2 0) fixedHead
    have high : carry q (R-3)=1 := far3.trans z1
    have mapped : nextColumns q R 3=9 := (mapR 3 (by omega)).trans currentNine
    have cell := accepted894FourteenNgCellLemma q R 3 0 1 9
      adR (by omega) zero low3 high mapped
    have selected : q 3=9 ∧ carry q 4=0 ∧ carry q (R-4)=1 := by
      rcases zero_one_nine_choices (q 3) (carry q 4) (carry q (R-4)) cell
        with kept | bad
      · exact kept
      · have forbidden : wordPrefix (columnSum r R) 4=[8,9,4,14] := by
          change wordPrefix q 4=[8,9,4,14]
          rw [prefix_four,q0,q1,q2,bad.1]
        exact False.elim
          (BEightNineFourFourteenImpossible.actual_eight_nine_four_fourteen_impossible
            (t-1) R r roomR canR forbidden)
    have fixedFour : wordPrefix (columnSum r R) 4=[8,9,4,9] := by
      change wordPrefix q 4=[8,9,4,9]
      rw [prefix_four,q0,q1,q2,selected.1]
    have cut4 := accepted894FourteenNongrowingNextCut q R 3 0 1
      zero selected.2.1 selected.2.2
    exact ⟨fixedFour,selected.2.1,selected.2.2,cut4⟩
  exact ⟨can,head,zbit,room,clock,r,R,canR,adR,widthR,roomR,next,mapR,
    zero,source,low1,far1,low2,far2,low3,far3,cut1,cut2,cut3,added⟩

private theorem strengthen_seven
    (t n : Nat) (d : Nat → Nat)
    (old : BSixNineEdgeReturn.SevenSixteenEightAt t n d) :
    SevenSixteenEightFourthAt t n d := by
  obtain ⟨can,head,room,clock,lowerFourth,upperFourth,nineRoom,
    r,R,canR,adR,roomR,width,next,mapR,one,source,
    low1,far1,low2,far2,low3,far3,smallFourth,fourthEquiv,fourthEq,
    cut1,cut2,cut3,older⟩ := old
  have refined := strengthen_sixteen (t-1) R 1 r older
  exact ⟨can,head,room,clock,lowerFourth,upperFourth,nineRoom,
    r,R,canR,adR,roomR,width,next,mapR,one,source,
    low1,far1,low2,far2,low3,far3,smallFourth,fourthEquiv,fourthEq,
    cut1,cut2,cut3,refined⟩

private theorem strengthen_fifteen
    (t n v : Nat) (d : Nat → Nat)
    (old : BSixNineEdgeReturn.FifteenTwelveEdgeAt t n v d) :
    FifteenTwelveEdgeFourthAt t n v d := by
  obtain ⟨can,head,vbit,room,clock,outerZero,r,R,canR,adR,width,
    roomR,next,mapR,zero,source,low1,far1,low2,far2,low3,far3,
    innerZero,cut1,cut2,cut3,older⟩ := old
  have refined := strengthen_seven (t-1) R r older
  exact ⟨can,head,vbit,room,clock,outerZero,r,R,canR,adR,width,
    roomR,next,mapR,zero,source,low1,far1,low2,far2,low3,far3,
    innerZero,cut1,cut2,cut3,refined⟩

private theorem strengthen_six
    (t n v : Nat) (d : Nat → Nat)
    (old : BSixNineEdgeReturn.SixNineEdgeAt t n v d) :
    SixNineEdgeFourthAt t n v d := by
  obtain ⟨can,head,vbit,room,clock,outerZero,outerOne,r,R,canR,adR,
    roomR,width,next,mapR,one,f,fbit,source,low1,far1,low2,far2,
    low3,far3,back,innerZero,cut1,cut2,cut3,older⟩ := old
  have refined := strengthen_fifteen (t-1) R v r older
  exact ⟨can,head,vbit,room,clock,outerZero,outerOne,r,R,canR,adR,
    roomR,width,next,mapR,one,f,fbit,source,low1,far1,low2,far2,
    low3,far3,back,innerZero,cut1,cut2,cut3,refined⟩

/-- The supplied complete return is retained as one conjunct. The stronger
tuple is built from those same four selected predecessors, without calling
any actual predecessor-selection theorem. -/
theorem same_six_nine_edge_fourth
    (t n v : Nat) (d : Nat → Nat)
    (old : BSixNineEdgeReturn.SixNineEdgeAt t n v d) :
    BSixNineEdgeReturn.SixNineEdgeAt t n v d ∧
      SixNineEdgeFourthAt t n v d := by
  exact ⟨old,strengthen_six t n v d old⟩

/-- The original6911/6912 entry is unchanged. Its accepted return is called
once, then strengthened on its supplied history. The fourth9 growing
alternative at the oldest894 row remains unrestricted. -/
theorem previous_six_nine_eleven_or_twelve_fourth
    (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,9,11+v]) :
    BSixNineEdgeReturn.SixNineEdgeAt t n v d ∧
      SixNineEdgeFourthAt t n v d := by
  have old := BSixNineEdgeReturn.previous_six_nine_eleven_or_twelve
    t n v d vbit room can head
  exact same_six_nine_edge_fourth t n v d old

#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.same_six_nine_edge_fourth
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.previous_six_nine_eleven_or_twelve_fourth
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.SixteenEighteenFourthAt
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.SevenSixteenEightFourthAt
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.FifteenTwelveEdgeFourthAt
#print axioms Direct196Overflow.BSixNineEdgeFourthReturn.SixNineEdgeFourthAt

end Direct196Overflow.BSixNineEdgeFourthReturn
