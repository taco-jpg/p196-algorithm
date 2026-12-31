import P196.Direct196Overflow.BThreeSevenSevenNineReturn
import P196.Direct196Overflow.BSixTwoOneObstruction
import P196.Direct196Overflow.BFwdW3TwelveThirteenReuse
import P196.Direct196Overflow.BTwelveFourTwelveSelectedReturn

/-!
# Selected SAME3779 history through the full12412 return

The entire accepted3779 witness tuple is retained literally as the first
conjunct under its original existential. On that SAME actual r/R, all-time1213
reuse forces a=0, accepted1243 excludes j=0, and the complete12412 family return
forces f=1. Its whole predecessor history is attached to that SAME r/R.
No supplier proof is copied. No335 or338 obstruction is imported.

This new source is uncompiled. The all-time1213 and12412 selected suppliers
are source-reviewed pending native acceptance at this packet's freeze.
The accepted621 and3779 receipts are bound separately; frozen earlier pending
labels are preserved in their original author packets.
-/

namespace Direct196Overflow.BThreeSevenSevenNineSelectedReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice (prefix_four)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem lift_seven_predecessor_clock
    (t : Nat) (h : 7≤t-1) : 8≤t := by omega

/-- The original3779 existential body is retained on the original r/R/a/j/f/l/c.
Only the selected bits, their width/clock consequences and the full12412
history on that same r/R are appended. -/
def ThreeSevenSevenNineSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 3=[3,7,7] ∧
  6≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R a j f l c : Nat),
    (
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
    5≤R ∧ 3≤t-1 ∧ R+1=n ∧ nextWidth (columnSum r R) R=n ∧
    (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
    carry (columnSum r R) R=1 ∧ a<2 ∧ j<2 ∧ f<2 ∧ l<2 ∧ c<2 ∧
    wordPrefix (columnSum r R) 3=[12,4+9*a,3+9*j] ∧
    carry (columnSum r R) 1=1 ∧ carry (columnSum r R) (R-1)=a ∧
    carry (columnSum r R) 2=a ∧ carry (columnSum r R) (R-2)=j ∧
    carry (columnSum r R) 3=j ∧ carry (columnSum r R) (R-3)=f ∧
    carry (columnSum r R) 4=l ∧ carry (columnSum r R) (R-4)=c ∧
    SevenColumn.carry (3+9*j) f=j ∧
    l=SevenColumn.carry (columnSum r R 3) j ∧
    SevenColumn.carry (columnSum r R 3) c=f ∧
    columnSum d n 3=(columnSum r R 3+j)%10+(3+9*j+f)%10 ∧
    actualState R (columnSum r R) 1=⟨1,1,a,Int.ofNat (2+a),true⟩ ∧
    actualState R (columnSum r R) 2=⟨1,a,j,Int.ofNat ((4+9*a+j)%10),true⟩ ∧
    actualState R (columnSum r R) 3=⟨1,j,f,Int.ofNat ((3+9*j+f)%10),true⟩ ∧
    actualState R (columnSum r R) 4=
      ⟨1,l,c,Int.ofNat ((columnSum r R 3+c)%10),true⟩ ∧
    OverflowTail [7,7,columnSum d n 3] (segment (columnSum r R) 1 3) 12 1 1 ∧
    (R=5 → j=1 ∧ f=a) ∧ (R=6 → f=j)) ∧
    columnSum r R 3=6+9*f ∧ l=f ∧ 7≤R ∧ 8≤n ∧
    (R=7 → f=0 ∧ c=j) ∧ (R=8 → c=f)
    ) ∧
    a=0 ∧ j=1 ∧ f=1 ∧ 10≤R ∧ 11≤n ∧ 8≤t ∧
    _root_.Direct196Overflow.BTwelveFourTwelveSelectedReturn.TwelveFourTwelveFifteenEarlierAt
      (t-1) R r

/-- Strengthen the SAME complete3779 history without selecting another row. -/
theorem refine_three_seven_seven_nine_history
    (t n : Nat) (d : Nat → Nat)
    (history :
      _root_.Direct196Overflow.BThreeSevenSevenNineReturn.ThreeSevenSevenNineEarlierAt t n d) :
    ThreeSevenSevenNineSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,j,f,l,c,body⟩ := history
  have kept := body
  rcases body with ⟨oldBody,olderFourth,_lowEq,_oldWideR,_oldWideN,_seven,_eight⟩
  rcases oldBody with ⟨canR,_adR,roomR,_clockR,width,_next,_maps,_mode,
    abit,jbit,fbit,_lbit,_cbit,source,_rest⟩
  have a0 : a=0 := by
    by_cases zero : a=0
    · exact zero
    · have one : a=1 := by omega
      have forbidden : wordPrefix (columnSum r R) 3=[12,13,3+9*j] := by
        simpa only [one,Nat.mul_one,Nat.reduceAdd] using source
      exact False.elim
        (_root_.Direct196Overflow.BFwdW3TwelveThirteenReuse.actual_twelve_thirteen_three_family_impossible
          (t-1) R j r jbit canR forbidden)
  have j1 : j=1 := by
    by_cases one : j=1
    · exact one
    · have zero : j=0 := by omega
      have forbidden : wordPrefix (columnSum r R) 3=[12,4,3] := by
        simpa only [a0,zero,Nat.mul_zero,Nat.add_zero] using source
      exact False.elim
        (_root_.Direct196Overflow.BSixTwoOneObstruction.actual_twelve_four_three_impossible
          (t-1) R r canR forbidden)
  have q0 : columnSum r R 0=12 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) source
  have q1 : columnSum r R 1=4+9*a :=
    congrArg (fun xs : List Nat => xs.getD 1 0) source
  have q2 : columnSum r R 2=3+9*j :=
    congrArg (fun xs : List Nat => xs.getD 2 0) source
  have source4 : wordPrefix (columnSum r R) 4=[12,4,12,6+9*f] := by
    simp only [prefix_four,q0,q1,q2,olderFourth,a0,j1,
      Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.reduceAdd]
  have selected :=
    _root_.Direct196Overflow.BTwelveFourTwelveSelectedReturn.previous_twelve_four_twelve_six_family
      (t-1) R f r roomR fbit canR source4
  have wideR : 10≤R := selected.2.2.2.1
  have clockR : 7≤t-1 := selected.2.2.2.2.1
  have wideN : 11≤n := by omega
  exact ⟨can,head,room,clock,r,R,a,j,f,l,c,kept,a0,j1,selected.1,
    wideR,wideN,lift_seven_predecessor_clock t clockR,selected.2⟩

/-- The original own-width-five actual entrance, with the strengthened history. -/
theorem previous_three_seven_seven_nine_selected
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,7,7,9]) :
    ThreeSevenSevenNineSelectedAt t n d := by
  exact refine_three_seven_seven_nine_history t n d
    (_root_.Direct196Overflow.BThreeSevenSevenNineReturn.previous_three_seven_seven_nine
      t n d room can head)

#print axioms Direct196Overflow.BThreeSevenSevenNineSelectedReturn.refine_three_seven_seven_nine_history
#print axioms Direct196Overflow.BThreeSevenSevenNineSelectedReturn.previous_three_seven_seven_nine_selected
#print axioms Direct196Overflow.BThreeSevenSevenNineSelectedReturn.ThreeSevenSevenNineSelectedAt
end Direct196Overflow.BThreeSevenSevenNineSelectedReturn
