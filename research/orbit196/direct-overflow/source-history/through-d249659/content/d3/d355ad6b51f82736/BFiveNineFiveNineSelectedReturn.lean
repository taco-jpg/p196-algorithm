import P196.Direct196Overflow.BFiveNineFiveNineReturn
import P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen

/-! SOURCE_ONLY_UNCOMPILED. The accepted actual144-third18 theorem removes
only the low-second growing arm of the SAME actual5959 predecessor.
The entire original witness body remains one conjunct; its nongrowing modes,
all fourth bits, physical cut states, widths and clock bounds are unchanged.
The new5959 parent is source-only. The144 supplier keeps its original
strict/replay/full-imported-audit three-gate qualification; no gate is replayed.
-/
namespace Direct196Overflow.BFiveNineFiveNineSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

def FiveNineFiveNineSelectedAt (t n : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,9,5,9] ∧
  8≤n ∧ 4≤t ∧ ∃ (r : Nat → Nat) (R : Nat),
    (Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R) ∧
     7≤R ∧ 3≤t-1 ∧ nextWidth (columnSum r R) R=n ∧
     (∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i) ∧
     _root_.Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineIncomingAt n R (columnSum r R)) ∧
    (carry (columnSum r R) R=1 → carry (columnSum r R) (R-1)=1)

theorem refine_five_nine_five_nine
    (t n : Nat) (d : Nat → Nat)
    (history : _root_.Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineEarlierAt t n d) :
    FiveNineFiveNineSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,old⟩ := history
  refine ⟨can,head,room,clock,r,R,old,?_⟩
  intro one
  obtain ⟨canR,_ad,roomR,_prior,_next,_maps,modes⟩ := old
  rcases modes with ⟨_width,zero,_ng⟩ | ⟨_width,_one,a,b,c,f,abit,bbit,_cbit,_fbit,source,_low1,far1,_rest⟩
  · omega
  · have q0 : columnSum r R 0=14 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have q1 : columnSum r R 1=4+9*a := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have q2 : columnSum r R 2=1+9*b := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have a1 : a=1 := by
      by_cases a0 : a=0
      · have pair : wordPrefix (columnSum r R) 2=[14,4] := by
          rw [Actual196FourteenSourceEighteenZeroReturn.prefix_two,q0,q1,a0]
        have eighteen :=
          (P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_third_history
            (t-1) R r (by omega) canR pair).1
        omega
      · omega
    exact far1.trans a1

theorem previous_five_nine_five_nine_selected
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,9,5,9]) :
    FiveNineFiveNineSelectedAt t n d := by
  exact refine_five_nine_five_nine t n d
    (_root_.Direct196Overflow.BFiveNineFiveNineReturn.previous_five_nine_five_nine t n d can head)

theorem selected_preserves_five_nine_five_nine
    (t n : Nat) (d : Nat → Nat)
    (history : FiveNineFiveNineSelectedAt t n d) :
    _root_.Direct196Overflow.BFiveNineFiveNineReturn.FiveNineFiveNineEarlierAt t n d := by
  obtain ⟨can,head,room,clock,r,R,old,_selection⟩ := history
  exact ⟨can,head,room,clock,r,R,old⟩

#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.refine_five_nine_five_nine
#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.previous_five_nine_five_nine_selected
#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.selected_preserves_five_nine_five_nine
#print axioms Direct196Overflow.BFiveNineFiveNineSelectedReturn.FiveNineFiveNineSelectedAt
end Direct196Overflow.BFiveNineFiveNineSelectedReturn
