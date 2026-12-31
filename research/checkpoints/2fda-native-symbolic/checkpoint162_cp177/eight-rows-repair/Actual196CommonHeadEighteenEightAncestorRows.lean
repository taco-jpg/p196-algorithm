import P196.Actual196SourceNineE8ConstrainedEighthExclusions

/-!
Exact saved local eight-prefix rows for the c=1,d=0,f=1 head18 ancestor study.
The three-row closed subtree excludes one concrete earlier parent at every
actual time. The four head18 roots remain open. Closed six-prefix branches
were reused without computing their eight-prefix predecessors. The other
saved rows are verified computation, not independent theorem families.
No earlier inverse row is re-enumerated outside this Lean certificate.
-/
namespace Actual196CommonHeadEighteenEightAncestorRows

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8ConstrainedEighthExclusions

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem computed_rows :
    prefixPredecessors [18,3,7,5,9,12,3,9] = [[9,1,13,12,4,6,1,9],[9,1,13,12,4,6,1,14],[9,1,13,12,9,5,11,14]] ∧
    prefixPredecessors [18,3,16,5,9,12,3,9] = [[9,1,18,2,4,16,1,4]] ∧
    prefixPredecessors [18,12,7,5,9,12,3,9] = [[9,6,3,12,14,5,11,14]] ∧
    prefixPredecessors [18,12,16,5,9,12,3,9] = [[9,6,8,2,9,16,1,4],[9,6,8,2,14,15,11,4],[9,6,8,2,14,15,11,9]] ∧
    prefixPredecessors [9,1,13,12,9,5,11,14] = [[4,10,16,5,9,12,15,6],[4,10,16,5,14,12,5,7]] ∧
    prefixPredecessors [9,1,18,2,4,16,1,4] = [[4,10,18,10,11,17,10,1]] ∧
    prefixPredecessors [9,6,3,12,14,5,11,14] = [[4,13,1,6,7,2,15,16]] ∧
    prefixPredecessors [9,6,8,2,9,16,1,4] = [[4,13,3,11,4,8,0,12],[4,13,3,11,9,7,10,11]] ∧
    prefixPredecessors [9,6,8,2,14,15,11,4] = [[4,13,3,11,6,17,15,1]] ∧
    prefixPredecessors [9,6,8,2,14,15,11,9] = [[4,13,3,11,6,17,15,4],[4,13,3,11,6,17,15,9]] ∧
    prefixPredecessors [4,10,16,5,9,12,15,6] = [[2,5,8,2,9,16,7,3],[2,5,8,2,14,15,17,2],[13,6,9,15,3,9,6,0],[13,6,9,15,3,18,6,0],[13,6,9,15,3,18,15,0],[13,6,9,15,3,18,15,9],[13,6,9,15,12,18,6,0],[13,6,9,15,12,18,15,0],[13,6,9,15,12,18,15,9]] ∧
    prefixPredecessors [4,10,16,5,14,12,5,7] = [[2,5,8,2,17,5,12,13],[13,6,9,15,8,4,1,6],[13,6,9,15,8,4,1,15],[13,6,9,15,8,4,10,6],[13,6,9,15,8,4,10,15],[13,6,9,15,8,13,1,6],[13,6,9,15,8,13,1,15],[13,6,9,15,8,13,10,6],[13,6,9,15,8,13,10,15],[13,6,9,15,17,4,1,6],[13,6,9,15,17,4,1,15],[13,6,9,15,17,4,10,6],[13,6,9,15,17,4,10,15],[13,6,9,15,17,13,1,6],[13,6,9,15,17,13,1,15],[13,6,9,15,17,13,10,6],[13,6,9,15,17,13,10,15]] ∧
    prefixPredecessors [4,10,18,10,11,17,10,1] = [[2,5,9,5,5,18,14,10]] ∧
    prefixPredecessors [4,13,1,6,7,2,15,16] = [[2,6,10,12,13,0,17,17]] ∧
    prefixPredecessors [4,13,3,11,9,7,10,11] = [[2,6,11,15,4,3,15,5],[2,6,11,15,9,3,5,5]] ∧
    prefixPredecessors [4,13,3,11,6,17,15,1] = [[2,6,11,15,2,18,17,0]] ∧
    prefixPredecessors [4,13,3,11,6,17,15,4] = [[2,6,11,15,2,18,17,1]] ∧
    prefixPredecessors [4,13,3,11,6,17,15,9] = [[2,6,11,15,2,18,17,4],[2,6,11,15,2,18,17,9]] ∧
    prefixPredecessors [2,5,8,2,9,16,7,3] = [[1,2,14,0,9,18,3,1],[1,2,14,0,14,17,13,1]] ∧
    prefixPredecessors [2,5,8,2,14,15,17,2] = [[1,2,14,0,17,7,8,11]] ∧
    prefixPredecessors [13,6,9,15,3,9,6,0] = [[6,13,4,7,11,14,2,10],[6,13,9,7,1,14,12,9]] ∧
    prefixPredecessors [13,6,9,15,3,18,6,0] = [[6,13,4,7,11,18,12,9]] ∧
    prefixPredecessors [13,6,9,15,3,18,15,0] = [] ∧
    prefixPredecessors [13,6,9,15,3,18,15,9] = [[6,13,4,7,11,18,17,4],[6,13,4,7,11,18,17,9]] ∧
    prefixPredecessors [13,6,9,15,12,18,6,0] = [[6,13,9,7,6,9,3,0]] ∧
    prefixPredecessors [13,6,9,15,12,18,15,0] = [[6,13,4,7,16,8,17,9],[6,13,9,7,6,9,7,10]] ∧
    prefixPredecessors [13,6,9,15,12,18,15,9] = [[6,13,4,7,16,8,17,14],[6,13,9,7,6,9,7,9],[6,13,9,7,6,9,7,14]] ∧
    prefixPredecessors [2,5,8,2,17,5,12,13] = [[1,2,14,0,18,12,5,16]] ∧
    prefixPredecessors [13,6,9,15,8,4,1,6] = [[6,13,4,7,14,1,10,12],[6,13,9,7,4,2,0,13]] ∧
    prefixPredecessors [13,6,9,15,8,4,1,15] = [[6,13,4,7,14,1,10,17],[6,13,9,7,4,2,0,17]] ∧
    prefixPredecessors [13,6,9,15,8,4,10,6] = [[6,13,4,7,14,1,15,2],[6,13,9,7,4,2,5,3]] ∧
    prefixPredecessors [13,6,9,15,8,4,10,15] = [[6,13,4,7,14,1,15,7],[6,13,9,7,4,2,5,7]] ∧
    prefixPredecessors [13,6,9,15,8,13,1,6] = [[6,13,4,7,14,6,0,13],[6,13,9,7,4,6,10,12]] ∧
    prefixPredecessors [13,6,9,15,8,13,1,15] = [[6,13,4,7,14,6,0,17],[6,13,9,7,4,6,10,17]] ∧
    prefixPredecessors [13,6,9,15,8,13,10,6] = [[6,13,4,7,14,6,5,3],[6,13,9,7,4,6,15,2]] ∧
    prefixPredecessors [13,6,9,15,8,13,10,15] = [[6,13,4,7,14,6,5,7],[6,13,9,7,4,6,15,7]] ∧
    prefixPredecessors [13,6,9,15,17,4,1,6] = [[6,13,4,7,18,11,10,2],[6,13,9,7,8,12,0,3]] ∧
    prefixPredecessors [13,6,9,15,17,4,1,15] = [[6,13,4,7,18,11,10,7],[6,13,9,7,8,12,0,7]] ∧
    prefixPredecessors [13,6,9,15,17,4,10,6] = [[6,13,4,7,18,11,14,12],[6,13,9,7,8,12,4,13]] ∧
    prefixPredecessors [13,6,9,15,17,4,10,15] = [[6,13,4,7,18,11,14,17],[6,13,9,7,8,12,4,17]] ∧
    prefixPredecessors [13,6,9,15,17,13,1,6] = [[6,13,4,7,18,16,0,3],[6,13,9,7,8,16,10,2]] ∧
    prefixPredecessors [13,6,9,15,17,13,1,15] = [[6,13,4,7,18,16,0,7],[6,13,9,7,8,16,10,7]] ∧
    prefixPredecessors [13,6,9,15,17,13,10,6] = [[6,13,4,7,18,16,4,13],[6,13,9,7,8,16,14,12]] ∧
    prefixPredecessors [13,6,9,15,17,13,10,15] = [[6,13,4,7,18,16,4,17],[6,13,9,7,8,16,14,17]] ∧
    prefixPredecessors [2,5,9,5,5,18,14,10] = [[1,2,9,12,12,8,17,4],[1,2,14,12,2,9,7,5]] ∧
    prefixPredecessors [2,6,10,12,13,0,17,17] = [[1,3,5,6,6,10,8,8]] ∧
    prefixPredecessors [2,6,11,15,4,3,15,5] = [[1,3,5,17,11,11,7,2]] ∧
    prefixPredecessors [2,6,11,15,9,3,5,5] = [[1,3,5,17,14,1,2,12],[11,4,7,8,1,2,3,2],[11,4,7,8,1,2,3,11],[11,4,7,8,1,2,12,2],[11,4,7,8,1,2,12,11],[11,4,7,8,1,11,3,2],[11,4,7,8,1,11,3,11],[11,4,7,8,1,11,12,2],[11,4,7,8,1,11,12,11],[11,4,7,8,10,2,3,2],[11,4,7,8,10,2,3,11],[11,4,7,8,10,2,12,2],[11,4,7,8,10,2,12,11],[11,4,7,8,10,11,3,2],[11,4,7,8,10,11,3,11],[11,4,7,8,10,11,12,2],[11,4,7,8,10,11,12,11],[11,4,7,17,1,2,3,2],[11,4,7,17,1,2,3,11],[11,4,7,17,1,2,12,2],[11,4,7,17,1,2,12,11],[11,4,7,17,1,11,3,2],[11,4,7,17,1,11,3,11],[11,4,7,17,1,11,12,2],[11,4,7,17,1,11,12,11],[11,4,7,17,10,2,3,2],[11,4,7,17,10,2,3,11],[11,4,7,17,10,2,12,2],[11,4,7,17,10,2,12,11],[11,4,7,17,10,11,3,2],[11,4,7,17,10,11,3,11],[11,4,7,17,10,11,12,2],[11,4,7,17,10,11,12,11],[11,4,16,8,1,2,3,2],[11,4,16,8,1,2,3,11],[11,4,16,8,1,2,12,2],[11,4,16,8,1,2,12,11],[11,4,16,8,1,11,3,2],[11,4,16,8,1,11,3,11],[11,4,16,8,1,11,12,2],[11,4,16,8,1,11,12,11],[11,4,16,8,10,2,3,2],[11,4,16,8,10,2,3,11],[11,4,16,8,10,2,12,2],[11,4,16,8,10,2,12,11],[11,4,16,8,10,11,3,2],[11,4,16,8,10,11,3,11],[11,4,16,8,10,11,12,2],[11,4,16,8,10,11,12,11],[11,4,16,17,1,2,3,2],[11,4,16,17,1,2,3,11],[11,4,16,17,1,2,12,2],[11,4,16,17,1,2,12,11],[11,4,16,17,1,11,3,2],[11,4,16,17,1,11,3,11],[11,4,16,17,1,11,12,2],[11,4,16,17,1,11,12,11],[11,4,16,17,10,2,3,2],[11,4,16,17,10,2,3,11],[11,4,16,17,10,2,12,2],[11,4,16,17,10,2,12,11],[11,4,16,17,10,11,3,2],[11,4,16,17,10,11,3,11],[11,4,16,17,10,11,12,2],[11,4,16,17,10,11,12,11],[11,13,7,8,1,2,3,2],[11,13,7,8,1,2,3,11],[11,13,7,8,1,2,12,2],[11,13,7,8,1,2,12,11],[11,13,7,8,1,11,3,2],[11,13,7,8,1,11,3,11],[11,13,7,8,1,11,12,2],[11,13,7,8,1,11,12,11],[11,13,7,8,10,2,3,2],[11,13,7,8,10,2,3,11],[11,13,7,8,10,2,12,2],[11,13,7,8,10,2,12,11],[11,13,7,8,10,11,3,2],[11,13,7,8,10,11,3,11],[11,13,7,8,10,11,12,2],[11,13,7,8,10,11,12,11],[11,13,7,17,1,2,3,2],[11,13,7,17,1,2,3,11],[11,13,7,17,1,2,12,2],[11,13,7,17,1,2,12,11],[11,13,7,17,1,11,3,2],[11,13,7,17,1,11,3,11],[11,13,7,17,1,11,12,2],[11,13,7,17,1,11,12,11],[11,13,7,17,10,2,3,2],[11,13,7,17,10,2,3,11],[11,13,7,17,10,2,12,2],[11,13,7,17,10,2,12,11],[11,13,7,17,10,11,3,2],[11,13,7,17,10,11,3,11],[11,13,7,17,10,11,12,2],[11,13,7,17,10,11,12,11],[11,13,16,8,1,2,3,2],[11,13,16,8,1,2,3,11],[11,13,16,8,1,2,12,2],[11,13,16,8,1,2,12,11],[11,13,16,8,1,11,3,2],[11,13,16,8,1,11,3,11],[11,13,16,8,1,11,12,2],[11,13,16,8,1,11,12,11],[11,13,16,8,10,2,3,2],[11,13,16,8,10,2,3,11],[11,13,16,8,10,2,12,2],[11,13,16,8,10,2,12,11],[11,13,16,8,10,11,3,2],[11,13,16,8,10,11,3,11],[11,13,16,8,10,11,12,2],[11,13,16,8,10,11,12,11],[11,13,16,17,1,2,3,2],[11,13,16,17,1,2,3,11],[11,13,16,17,1,2,12,2],[11,13,16,17,1,2,12,11],[11,13,16,17,1,11,3,2],[11,13,16,17,1,11,3,11],[11,13,16,17,1,11,12,2],[11,13,16,17,1,11,12,11],[11,13,16,17,10,2,3,2],[11,13,16,17,10,2,3,11],[11,13,16,17,10,2,12,2],[11,13,16,17,10,2,12,11],[11,13,16,17,10,11,3,2],[11,13,16,17,10,11,3,11],[11,13,16,17,10,11,12,2],[11,13,16,17,10,11,12,11]] ∧
    prefixPredecessors [2,6,11,15,2,18,17,0] = [] ∧
    prefixPredecessors [2,6,11,15,2,18,17,1] = [[1,3,5,17,10,18,18,0]] ∧
    prefixPredecessors [2,6,11,15,2,18,17,4] = [[1,3,5,17,10,18,18,1]] ∧
    prefixPredecessors [2,6,11,15,2,18,17,9] = [[1,3,5,17,10,18,18,4],[1,3,5,17,10,18,18,9]] ∧
    prefixPredecessors [1,2,14,0,9,18,3,1] = [] ∧
    prefixPredecessors [1,2,14,0,14,17,13,1] = [] ∧
    prefixPredecessors [1,2,14,0,17,7,8,11] = [] ∧
    prefixPredecessors [6,13,4,7,11,14,2,10] = [[3,6,12,3,5,17,0,15]] ∧
    prefixPredecessors [6,13,9,7,1,14,12,9] = [[3,6,9,13,10,6,16,4],[3,6,9,13,10,6,16,9],[3,6,14,13,0,7,6,4]] ∧
    prefixPredecessors [6,13,4,7,11,18,12,9] = [] ∧
    prefixPredecessors [6,13,4,7,11,18,17,4] = [] ∧
    prefixPredecessors [6,13,4,7,11,18,17,9] = [] ∧
    prefixPredecessors [6,13,9,7,6,9,3,0] = [[3,6,9,13,12,14,1,0],[3,6,14,13,2,9,11,9]] ∧
    prefixPredecessors [6,13,4,7,16,8,17,9] = [[3,6,12,3,8,4,8,9],[3,6,12,3,8,4,8,14]] ∧
    prefixPredecessors [6,13,9,7,6,9,7,10] = [[3,6,9,13,12,14,3,5],[3,6,14,13,2,9,13,14],[3,6,14,13,2,14,13,4],[15,7,2,5,1,17,9,0],[15,7,2,5,10,17,9,0],[15,7,2,14,1,17,9,0],[15,7,2,14,10,17,9,0],[15,7,11,5,1,17,9,0],[15,7,11,5,10,17,9,0],[15,7,11,14,1,17,9,0],[15,7,11,14,10,17,9,0],[15,16,2,5,1,17,9,0],[15,16,2,5,10,17,9,0],[15,16,2,14,1,17,9,0],[15,16,2,14,10,17,9,0],[15,16,11,5,1,17,9,0],[15,16,11,5,10,17,9,0],[15,16,11,14,1,17,9,0],[15,16,11,14,10,17,9,0]] ∧
    prefixPredecessors [6,13,4,7,16,8,17,14] = [[3,6,12,3,8,4,8,17]] ∧
    prefixPredecessors [6,13,9,7,6,9,7,9] = [[3,6,9,13,12,14,3,4],[3,6,14,13,2,9,13,14],[3,6,14,13,2,14,13,4],[3,6,14,13,2,14,13,9],[15,7,2,5,1,17,9,9],[15,7,2,5,10,17,9,9],[15,7,2,14,1,17,9,9],[15,7,2,14,10,17,9,9],[15,7,11,5,1,17,9,9],[15,7,11,5,10,17,9,9],[15,7,11,14,1,17,9,9],[15,7,11,14,10,17,9,9],[15,16,2,5,1,17,9,9],[15,16,2,5,10,17,9,9],[15,16,2,14,1,17,9,9],[15,16,2,14,10,17,9,9],[15,16,11,5,1,17,9,9],[15,16,11,5,10,17,9,9],[15,16,11,14,1,17,9,9],[15,16,11,14,10,17,9,9]] ∧
    prefixPredecessors [6,13,9,7,6,9,7,14] = [[3,6,9,13,12,14,3,7],[3,6,14,13,2,9,13,16],[3,6,14,13,2,14,13,6],[15,7,2,5,1,17,9,4],[15,7,2,5,10,17,9,4],[15,7,2,14,1,17,9,4],[15,7,2,14,10,17,9,4],[15,7,11,5,1,17,9,4],[15,7,11,5,10,17,9,4],[15,7,11,14,1,17,9,4],[15,7,11,14,10,17,9,4],[15,16,2,5,1,17,9,4],[15,16,2,5,10,17,9,4],[15,16,2,14,1,17,9,4],[15,16,2,14,10,17,9,4],[15,16,11,5,1,17,9,4],[15,16,11,5,10,17,9,4],[15,16,11,14,1,17,9,4],[15,16,11,14,10,17,9,4]] ∧
    prefixPredecessors [1,2,14,0,18,12,5,16] = [] ∧
    prefixPredecessors [6,13,4,7,14,1,10,12] = [[3,6,12,3,7,0,15,5]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

private theorem dead000 : EightAncestorDead [2,6,11,15,2,18,17,0] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [2,6,11,15,2,18,17,0] = [] :=
      computed_rows.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem dead001 : EightAncestorDead [4,13,3,11,6,17,15,1] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [4,13,3,11,6,17,15,1] = [[2,6,11,15,2,18,17,0]] :=
      computed_rows.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead000

theorem selected_parent_dead : EightAncestorDead [9,6,8,2,14,15,11,4] := by
  apply EightAncestorDead.step
  · unfold BreaksEightOuterReflection
    decide
  · intro q hq
    have htable : prefixPredecessors [9,6,8,2,14,15,11,4] = [[4,13,3,11,6,17,15,1]] :=
      computed_rows.2.2.2.2.2.2.2.2.1
    rw [htable] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    subst q
    exact dead001

theorem selected_parent_actual_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 8≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=[9,6,8,2,14,15,11,4]) : False :=
  eight_ancestor_dead_actual_impossible selected_parent_dead t L d hL hd hp

#print axioms Actual196CommonHeadEighteenEightAncestorRows.computed_rows
#print axioms Actual196CommonHeadEighteenEightAncestorRows.selected_parent_dead
#print axioms Actual196CommonHeadEighteenEightAncestorRows.selected_parent_actual_impossible

end Actual196CommonHeadEighteenEightAncestorRows
