import P196.Direct196Overflow.BSixFourteenFifteenFourthSelected
import P196.Direct196Overflow.BThirteenNineElevenBoundary

/-! SOURCE_ONLY_UNCOMPILED. Keep the whole strongest supplied13911 boundary
tuple. Its already-selected61415 predecessor history is projected on the
SAME rows before the new fourth refinement; no history is reselected.
The old low4=1 corner is retained and now reaches the selected377 fourth9
return through the new61415 predicate. Pending parents remain explicit.
-/
namespace Direct196Overflow.BThirteenNineElevenFourthSelected
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
open BSixFourteenFifteenReturn
open BSixFourteenFifteenFourthSelected
open BThirteenNineElevenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000


def ThirteenNineElevenFourthSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,11] ∧ 7≤n ∧ 4≤t ∧ 8≤n ∧ 11≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
    (
    (
    Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    R=n ∧ 7≤R ∧ 3≤t-1 ∧
    nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=0 ∧
    NoOverflow [13,9,11,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0 ∧
    wordPrefix (columnSum r R) 3=[6,14,15] ∧
    carry (columnSum r R) 1=0 ∧ carry (columnSum r R) (R-1)=1 ∧
    carry (columnSum r R) 2=1 ∧ carry (columnSum r R) (R-2)=1 ∧
    carry (columnSum r R) 3=1 ∧ carry (columnSum r R) (R-3)=0 ∧
    actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩ ∧
    actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩ ∧
    actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩ ∧
    l<2 ∧ c<2 ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    l=SevenColumn.carry (columnSum r R 3) 1 ∧
    SevenColumn.carry (columnSum r R 3) c=0 ∧
    columnSum d n 3=(columnSum r R 3+1)%10+(columnSum r R 3+c)%10 ∧
    actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩
    ) ∧ BSixFourteenFifteenBoundary.SixFourteenFifteenBoundaryAt (t-1) R r
    ) ∧
    SixFourteenFifteenFourthSelectedAt (t-1) R r ∧
    (l=1 → columnSum r R 3=9 ∧ c=0 ∧ columnSum d n 3=9 ∧ 9≤n)


/-- Refine the supplied strongest13911 history. The old r/R/l/c tuple and
its complete61415 boundary remain literal, including its selected s/S. -/
theorem refine_thirteen_nine_eleven_fourth_selected
    (t n : Nat) (d : Nat → Nat)
    (history : ThirteenNineElevenBoundaryAt t n d) :
    ThirteenNineElevenFourthSelectedAt t n d := by
  rcases history with ⟨can,head,room,clock,wide,age,r,R,l,c,body,older⟩
  have oldBoundary := older
  rcases older with ⟨canR,headR,roomR,clockR,_wideR,_ageR,s,S,details,_wideS,_growingWidth⟩
  have sameEarlier : SixFourteenFifteenEarlierAt (t-1) R r :=
    ⟨canR,headR,roomR,clockR,s,S,details⟩
  have selected := refine_six_fourteen_fifteen_fourth_selected (t-1) R r sameEarlier
  refine ⟨can,head,room,clock,wide,age,r,R,l,c,⟨body,oldBoundary⟩,selected,?_⟩
  intro l1
  rcases body with ⟨_canR,_adR,width,_roomR,_clockR,_next,_mapR,_zero,_trace,
    _source,_low1,_far1,_low2,_far2,_low3,_far3,_cut1,_cut2,_cut3,
    _lbit,_cbit,_low4,_far4,forward,reverse,emission,_cut4⟩
  simp only [SevenColumn.carry] at forward reverse
  have E9 : columnSum r R 3=9 := by omega
  have c0 : c=0 := by omega
  have current : columnSum d n 3=9 := by omega
  have selectedDetails := selected
  rcases selectedDetails with ⟨_can,_head,_room,_clock,u,U,_body,_growing,nineCase⟩
  have ownWide : 9≤R := (nineCase E9).2.2.2.1
  exact ⟨E9,c0,current,by omega⟩

/-- The complete old13911 boundary is obtained once under the original
room-four/canonical/head-three entry, then refined without another selector. -/
theorem previous_thirteen_nine_eleven_fourth_selected
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,9,11]) :
    ThirteenNineElevenFourthSelectedAt t n d := by
  exact refine_thirteen_nine_eleven_fourth_selected t n d
    (BThirteenNineElevenBoundary.previous_thirteen_nine_eleven_boundary
      t n d room can head)

end Direct196Overflow.BThirteenNineElevenFourthSelected

#print axioms Direct196Overflow.BThirteenNineElevenFourthSelected.refine_thirteen_nine_eleven_fourth_selected
#print axioms Direct196Overflow.BThirteenNineElevenFourthSelected.previous_thirteen_nine_eleven_fourth_selected
#print axioms Direct196Overflow.BThirteenNineElevenFourthSelected.ThirteenNineElevenFourthSelectedAt
