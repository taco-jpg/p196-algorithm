import P196.Actual196NongrowthAdjacency.TenFifteenNineNineHighFifth
import P196.Actual196NongrowthAdjacency.FiveSevenNineNineFifthBound
import P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingHistory

/-! Exact supplied actual101599 incoming history, excluding its high5799 arm
and preserving the SAME5791413 predecessor with its full growing ancestry.
SOURCE_ONLY: imported new continuations require their own native acceptance. -/
namespace P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterAncestry
open P196.Actual196NongrowthAdjacency.FiveSevenNineNineFifthBound
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def EarlierHistory (t L X : Nat) (d : Nat → Nat) : Prop :=
  TenFifteenNineNineHighFifth.IncomingHistory t L X d ∧
  ∃ e K,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    NoOverflow [10,15,9,9,X] (wordPrefix (columnSum e K) 5) 0 0 ∧
    wordPrefix (columnSum e K) 5=[5,7,9,14,13] ∧
    FiveSevenNineFourteenEarlierHistory (t-1) K e ∧
    FifthGrowingHistory (t-1) K e

theorem earlier_history_preserves_incoming
    (t L X : Nat) (d : Nat → Nat)
    (history : EarlierHistory t L X d) :
    TenFifteenNineNineHighFifth.IncomingHistory t L X d := by
  exact history.1

theorem refine_supplied_incoming
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (history : TenFifteenNineNineHighFifth.IncomingHistory t L X d) :
    EarlierHistory t L X d := by
  refine ⟨history,?_⟩
  obtain ⟨_can,_word,choice,e,K,oldCan,join,next,map,mode,raw,selected⟩ := history
  have exactWord : wordPrefix (columnSum e K) 5=[5,7,9,14,13] := by
    rcases selected with high | exactBranch
    · have four := congrArg (List.take 4) high
      change wordPrefix (columnSum e K) 4=[5,7,9,9] at four
      have bound := actual_five_seven_nine_nine_fifth_le_twelve
        (t-1) K e (by omega) oldCan four
      have fifth := congrArg (fun s : List Nat => s.getD 4 0) high
      change columnSum e K 4=10+X/2 at fifth
      rcases choice with rfl | rfl <;> omega
    · exact exactBranch
  obtain ⟨earlier,fifthHistory⟩ :=
    actual_five_seven_nine_fourteen_thirteen_growing_history
      (t-1) K e (by omega) oldCan exactWord
  exact ⟨e,K,oldCan,join,next,map,mode,raw,exactWord,earlier,fifthHistory⟩

theorem actual_ten_fifteen_nine_nine_exact_earlier_history
    (t L X : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[10,15,9,9,X])
    (choice : X=7 ∨ X=8) : EarlierHistory t L X d := by
  exact refine_supplied_incoming t L X d hL
    (TenFifteenNineNineHighFifth.actual_ten_fifteen_nine_nine_high_fifth_incoming
      t L X d hL can word choice)

#print axioms earlier_history_preserves_incoming
#print axioms refine_supplied_incoming
#print axioms actual_ten_fifteen_nine_nine_exact_earlier_history
end P196.Actual196NongrowthAdjacency.TenFifteenNineNineExactHistory
