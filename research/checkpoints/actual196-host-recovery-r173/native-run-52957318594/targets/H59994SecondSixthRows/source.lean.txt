import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterDescent

/-! SOURCE_ONLY_UNCOMPILED. Exact complete inverse for the selected sixth
range of the second retained H59994 residual. No actual occurrence asserted. -/
namespace P196.Actual196NongrowthAdjacency.H59994SecondSixthRows
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem selected_second_residual_predecessors
    (X : Nat) (lo : 4≤X) (hi : X≤9) :
    prefixPredecessors [2,14,14,4,2,X] = [[1,7,7,2,1,X/2]] := by
  have hx : X=4 ∨ X=5 ∨ X=6 ∨ X=7 ∨ X=8 ∨ X=9 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem supplied_second_residual_sixth
    (t W : Nat) (d e : Nat → Nat) (K mode X : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 4≤X) (hi : X≤9)
    (word : wordPrefix (columnSum d W) 6=[2,14,14,4,2,X]) :
    PreviousColumnRow t W d e K mode ∧
    wordPrefix (columnSum e K) 6=[1,7,7,2,1,X/2] ∧
    2≤columnSum e K 5 ∧ columnSum e K 5≤4 := by
  have ad := canonical_admissible _ _ _ history.1
  have member := actual_mem_prefixPredecessors
    (columnSum e K) K 6 ad (by decide) sourceRoom
  have image : wordPrefix (nextColumns (columnSum e K) K) 6 =
      wordPrefix (columnSum d W) 6 := by
    change [nextColumns (columnSum e K) K 0,nextColumns (columnSum e K) K 1,
      nextColumns (columnSum e K) K 2,nextColumns (columnSum e K) K 3,
      nextColumns (columnSum e K) K 4,nextColumns (columnSum e K) K 5] =
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,
       columnSum d W 3,columnSum d W 4,columnSum d W 5]
    rw [history.2.2.1 0 (by omega),history.2.2.1 1 (by omega),
      history.2.2.1 2 (by omega),history.2.2.1 3 (by omega),
      history.2.2.1 4 (by omega),history.2.2.1 5 (by omega)]
  rw [image,word,selected_second_residual_predecessors X lo hi] at member
  have selected : wordPrefix (columnSum e K) 6=[1,7,7,2,1,X/2] := by
    simpa only [List.mem_singleton] using member
  have fifth := congrArg (fun xs : List Nat => xs.getD 5 0) selected
  change columnSum e K 5=X/2 at fifth
  exact ⟨history,selected,by omega,by omega⟩

#print axioms selected_second_residual_predecessors
#print axioms supplied_second_residual_sixth
end P196.Actual196NongrowthAdjacency.H59994SecondSixthRows
