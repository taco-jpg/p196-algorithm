import P196.Direct196Overflow.BSixFourteenFifteenBoundary
import P196.Direct196Overflow.BThirteenNineElevenReturn

/-!
SOURCE_ONLY same-row consumer. The entire13911 mode-free predecessor body is
kept as one conjunct, with the complete new61415 boundary history appended
on its SAME selected r/R. The old source fourth9/low4=1 corner is unchanged.
No new current fourth, width or clock entry condition is added.
-/
namespace Direct196Overflow.BThirteenNineElevenBoundary
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open SevenColumnProjection Direct196Overflow
open SevenColumn (NoOverflow)
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem lift_ten_pred_clock (t : Nat) (h : 10≤t-1) : 11≤t := by
  omega

def ThirteenNineElevenBoundaryAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 3=[13,9,11] ∧ 7≤n ∧ 4≤t ∧ 8≤n ∧ 11≤t ∧
  ∃ (r : Nat → Nat) (R l c : Nat),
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

/-- The supplied complete13911 history is refined on its exact selected r;
only that row's still-older61415 history is selected, exactly once. -/
theorem refine_thirteen_nine_eleven_history
    (t n : Nat) (d : Nat → Nat)
    (history : BThirteenNineElevenReturn.ThirteenNineElevenEarlierAt t n d) :
    ThirteenNineElevenBoundaryAt t n d := by
  rcases history with ⟨can,head,room,clock,r,R,l,c,body⟩
  have details := body
  rcases details with ⟨canR,_adR,width,roomR,_age,_next,_map,_zero,_trace,
    source,_low1,_far1,_low2,_far2,_low3,_far3,_cut1,_cut2,_cut3,
    _lbit,_cbit,_low4,_far4,_forward,_reverse,_emission,_cut4⟩
  have boundary := BSixFourteenFifteenBoundary.previous_six_fourteen_fifteen_boundary
    (t-1) R r (by omega) canR source
  have boundaryDetails := boundary
  rcases boundaryDetails with ⟨_can,_head,_room,_clock,room8,clock10,_history⟩
  exact ⟨can,head,room,clock,by omega,lift_ten_pred_clock t clock10,r,R,l,c,body,boundary⟩

/-- The original13911 entry is unchanged; its return is called once. -/
theorem previous_thirteen_nine_eleven_boundary
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,9,11]) :
    ThirteenNineElevenBoundaryAt t n d := by
  exact refine_thirteen_nine_eleven_history t n d
    (BThirteenNineElevenReturn.previous_thirteen_nine_eleven t n d room can head)

end Direct196Overflow.BThirteenNineElevenBoundary

#print axioms Direct196Overflow.BThirteenNineElevenBoundary.refine_thirteen_nine_eleven_history
#print axioms Direct196Overflow.BThirteenNineElevenBoundary.previous_thirteen_nine_eleven_boundary
#print axioms Direct196Overflow.BThirteenNineElevenBoundary.ThirteenNineElevenBoundaryAt
