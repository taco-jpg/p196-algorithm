import P196.VerticalStack.PrebadgeFixedObservationCacheStart

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation
open Agent107.FoldedTransducer Agent107.FoldedDFA
open PrefixCache

set_option Elab.async false

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/- The finite checks below concern only the two displayed port words.
The numeric transition implementation is connected to the original
Transition/Terminal relation by the unchanged imported support proofs. -/

private def inputChunk_2_36 : List CausalView := [(.full [9,18] (some 8)),(.full [9,18] (some 10)),(.full [9,18] (some 12)),(.full [9,18] (some 14)),(.full [9,18] (some 16)),(.full [9,18] (some 18)),(.full [10,0] none),(.full [10,0] (some 0)),(.full [10,0] (some 2)),(.full [10,0] (some 4)),(.full [10,0] (some 6)),(.full [10,0] (some 8)),(.full [10,0] (some 10)),(.full [10,0] (some 12)),(.full [10,0] (some 14)),(.full [10,0] (some 16)),(.full [10,0] (some 18)),(.full [10,1] none),(.full [10,1] (some 0)),(.full [10,1] (some 2)),(.full [10,1] (some 4)),(.full [10,1] (some 6)),(.full [10,1] (some 8)),(.full [10,1] (some 10)),(.full [10,1] (some 12)),(.full [10,1] (some 14)),(.full [10,1] (some 16)),(.full [10,1] (some 18)),(.full [10,2] none),(.full [10,2] (some 0)),(.full [10,2] (some 2)),(.full [10,2] (some 4)),(.full [10,2] (some 6)),(.full [10,2] (some 8)),(.full [10,2] (some 10)),(.full [10,2] (some 12)),(.full [10,2] (some 14)),(.full [10,2] (some 16)),(.full [10,2] (some 18)),(.full [10,3] none),(.full [10,3] (some 0)),(.full [10,3] (some 2)),(.full [10,3] (some 4)),(.full [10,3] (some 6)),(.full [10,3] (some 8)),(.full [10,3] (some 10)),(.full [10,3] (some 12)),(.full [10,3] (some 14)),(.full [10,3] (some 16)),(.full [10,3] (some 18)),(.full [10,4] none),(.full [10,4] (some 0)),(.full [10,4] (some 2)),(.full [10,4] (some 4)),(.full [10,4] (some 6)),(.full [10,4] (some 8)),(.full [10,4] (some 10)),(.full [10,4] (some 12)),(.full [10,4] (some 14)),(.full [10,4] (some 16)),(.full [10,4] (some 18)),(.full [10,5] none),(.full [10,5] (some 0)),(.full [10,5] (some 2))]

private def inputRows_2_36 : List (CausalView × Nat) := [((.full [9,18] (some 8)),0),((.full [9,18] (some 10)),0),((.full [9,18] (some 12)),0),((.full [9,18] (some 14)),0),((.full [9,18] (some 16)),0),((.full [9,18] (some 18)),0),((.full [10,0] none),0),((.full [10,0] (some 0)),0),((.full [10,0] (some 2)),0),((.full [10,0] (some 4)),0),((.full [10,0] (some 6)),0),((.full [10,0] (some 8)),0),((.full [10,0] (some 10)),0),((.full [10,0] (some 12)),0),((.full [10,0] (some 14)),0),((.full [10,0] (some 16)),0),((.full [10,0] (some 18)),0),((.full [10,1] none),0),((.full [10,1] (some 0)),0),((.full [10,1] (some 2)),0),((.full [10,1] (some 4)),0),((.full [10,1] (some 6)),0),((.full [10,1] (some 8)),0),((.full [10,1] (some 10)),0),((.full [10,1] (some 12)),0),((.full [10,1] (some 14)),0),((.full [10,1] (some 16)),0),((.full [10,1] (some 18)),0),((.full [10,2] none),0),((.full [10,2] (some 0)),0),((.full [10,2] (some 2)),0),((.full [10,2] (some 4)),0),((.full [10,2] (some 6)),0),((.full [10,2] (some 8)),0),((.full [10,2] (some 10)),0),((.full [10,2] (some 12)),0),((.full [10,2] (some 14)),0),((.full [10,2] (some 16)),0),((.full [10,2] (some 18)),0),((.full [10,3] none),0),((.full [10,3] (some 0)),0),((.full [10,3] (some 2)),0),((.full [10,3] (some 4)),0),((.full [10,3] (some 6)),0),((.full [10,3] (some 8)),0),((.full [10,3] (some 10)),0),((.full [10,3] (some 12)),0),((.full [10,3] (some 14)),0),((.full [10,3] (some 16)),0),((.full [10,3] (some 18)),0),((.full [10,4] none),0),((.full [10,4] (some 0)),0),((.full [10,4] (some 2)),0),((.full [10,4] (some 4)),0),((.full [10,4] (some 6)),0),((.full [10,4] (some 8)),0),((.full [10,4] (some 10)),0),((.full [10,4] (some 12)),0),((.full [10,4] (some 14)),0),((.full [10,4] (some 16)),0),((.full [10,4] (some 18)),0),((.full [10,5] none),0),((.full [10,5] (some 0)),0),((.full [10,5] (some 2)),0)]

private theorem prefix_check_2_36 :
    inputChunk_2_36.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_36.map Prod.fst = inputChunk_2_36 := by decide
  have hh := rows_cover inputRows_2_36 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_36, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_36

private def inputChunk_2_37 : List CausalView := [(.full [10,5] (some 4)),(.full [10,5] (some 6)),(.full [10,5] (some 8)),(.full [10,5] (some 10)),(.full [10,5] (some 12)),(.full [10,5] (some 14)),(.full [10,5] (some 16)),(.full [10,5] (some 18)),(.full [10,6] none),(.full [10,6] (some 0)),(.full [10,6] (some 2)),(.full [10,6] (some 4)),(.full [10,6] (some 6)),(.full [10,6] (some 8)),(.full [10,6] (some 10)),(.full [10,6] (some 12)),(.full [10,6] (some 14)),(.full [10,6] (some 16)),(.full [10,6] (some 18)),(.full [10,7] none),(.full [10,7] (some 0)),(.full [10,7] (some 2)),(.full [10,7] (some 4)),(.full [10,7] (some 6)),(.full [10,7] (some 8)),(.full [10,7] (some 10)),(.full [10,7] (some 12)),(.full [10,7] (some 14)),(.full [10,7] (some 16)),(.full [10,7] (some 18)),(.full [10,8] none),(.full [10,8] (some 0)),(.full [10,8] (some 2)),(.full [10,8] (some 4)),(.full [10,8] (some 6)),(.full [10,8] (some 8)),(.full [10,8] (some 10)),(.full [10,8] (some 12)),(.full [10,8] (some 14)),(.full [10,8] (some 16)),(.full [10,8] (some 18)),(.full [10,9] none),(.full [10,9] (some 0)),(.full [10,9] (some 2)),(.full [10,9] (some 4)),(.full [10,9] (some 6)),(.full [10,9] (some 8)),(.full [10,9] (some 10)),(.full [10,9] (some 12)),(.full [10,9] (some 14)),(.full [10,9] (some 16)),(.full [10,9] (some 18)),(.full [10,10] none),(.full [10,10] (some 0)),(.full [10,10] (some 2)),(.full [10,10] (some 4)),(.full [10,10] (some 6)),(.full [10,10] (some 8)),(.full [10,10] (some 10)),(.full [10,10] (some 12)),(.full [10,10] (some 14)),(.full [10,10] (some 16)),(.full [10,10] (some 18)),(.full [10,11] none)]

private def inputRows_2_37 : List (CausalView × Nat) := [((.full [10,5] (some 4)),0),((.full [10,5] (some 6)),0),((.full [10,5] (some 8)),0),((.full [10,5] (some 10)),0),((.full [10,5] (some 12)),0),((.full [10,5] (some 14)),0),((.full [10,5] (some 16)),0),((.full [10,5] (some 18)),0),((.full [10,6] none),0),((.full [10,6] (some 0)),0),((.full [10,6] (some 2)),0),((.full [10,6] (some 4)),0),((.full [10,6] (some 6)),0),((.full [10,6] (some 8)),0),((.full [10,6] (some 10)),0),((.full [10,6] (some 12)),0),((.full [10,6] (some 14)),0),((.full [10,6] (some 16)),0),((.full [10,6] (some 18)),0),((.full [10,7] none),0),((.full [10,7] (some 0)),0),((.full [10,7] (some 2)),0),((.full [10,7] (some 4)),0),((.full [10,7] (some 6)),0),((.full [10,7] (some 8)),0),((.full [10,7] (some 10)),0),((.full [10,7] (some 12)),0),((.full [10,7] (some 14)),0),((.full [10,7] (some 16)),0),((.full [10,7] (some 18)),0),((.full [10,8] none),0),((.full [10,8] (some 0)),0),((.full [10,8] (some 2)),0),((.full [10,8] (some 4)),0),((.full [10,8] (some 6)),0),((.full [10,8] (some 8)),0),((.full [10,8] (some 10)),0),((.full [10,8] (some 12)),0),((.full [10,8] (some 14)),0),((.full [10,8] (some 16)),0),((.full [10,8] (some 18)),0),((.full [10,9] none),0),((.full [10,9] (some 0)),0),((.full [10,9] (some 2)),0),((.full [10,9] (some 4)),0),((.full [10,9] (some 6)),0),((.full [10,9] (some 8)),0),((.full [10,9] (some 10)),0),((.full [10,9] (some 12)),0),((.full [10,9] (some 14)),0),((.full [10,9] (some 16)),0),((.full [10,9] (some 18)),0),((.full [10,10] none),0),((.full [10,10] (some 0)),0),((.full [10,10] (some 2)),0),((.full [10,10] (some 4)),0),((.full [10,10] (some 6)),0),((.full [10,10] (some 8)),0),((.full [10,10] (some 10)),0),((.full [10,10] (some 12)),0),((.full [10,10] (some 14)),0),((.full [10,10] (some 16)),0),((.full [10,10] (some 18)),0),((.full [10,11] none),0)]

private theorem prefix_check_2_37 :
    inputChunk_2_37.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_37.map Prod.fst = inputChunk_2_37 := by decide
  have hh := rows_cover inputRows_2_37 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_37, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_37

private def inputChunk_2_38 : List CausalView := [(.full [10,11] (some 0)),(.full [10,11] (some 2)),(.full [10,11] (some 4)),(.full [10,11] (some 6)),(.full [10,11] (some 8)),(.full [10,11] (some 10)),(.full [10,11] (some 12)),(.full [10,11] (some 14)),(.full [10,11] (some 16)),(.full [10,11] (some 18)),(.full [10,12] none),(.full [10,12] (some 0)),(.full [10,12] (some 2)),(.full [10,12] (some 4)),(.full [10,12] (some 6)),(.full [10,12] (some 8)),(.full [10,12] (some 10)),(.full [10,12] (some 12)),(.full [10,12] (some 14)),(.full [10,12] (some 16)),(.full [10,12] (some 18)),(.full [10,13] none),(.full [10,13] (some 0)),(.full [10,13] (some 2)),(.full [10,13] (some 4)),(.full [10,13] (some 6)),(.full [10,13] (some 8)),(.full [10,13] (some 10)),(.full [10,13] (some 12)),(.full [10,13] (some 14)),(.full [10,13] (some 16)),(.full [10,13] (some 18)),(.full [10,14] none),(.full [10,14] (some 0)),(.full [10,14] (some 2)),(.full [10,14] (some 4)),(.full [10,14] (some 6)),(.full [10,14] (some 8)),(.full [10,14] (some 10)),(.full [10,14] (some 12)),(.full [10,14] (some 14)),(.full [10,14] (some 16)),(.full [10,14] (some 18)),(.full [10,15] none),(.full [10,15] (some 0)),(.full [10,15] (some 2)),(.full [10,15] (some 4)),(.full [10,15] (some 6)),(.full [10,15] (some 8)),(.full [10,15] (some 10)),(.full [10,15] (some 12)),(.full [10,15] (some 14)),(.full [10,15] (some 16)),(.full [10,15] (some 18)),(.full [10,16] none),(.full [10,16] (some 0)),(.full [10,16] (some 2)),(.full [10,16] (some 4)),(.full [10,16] (some 6)),(.full [10,16] (some 8)),(.full [10,16] (some 10)),(.full [10,16] (some 12)),(.full [10,16] (some 14)),(.full [10,16] (some 16))]

private def inputRows_2_38 : List (CausalView × Nat) := [((.full [10,11] (some 0)),0),((.full [10,11] (some 2)),0),((.full [10,11] (some 4)),0),((.full [10,11] (some 6)),0),((.full [10,11] (some 8)),0),((.full [10,11] (some 10)),0),((.full [10,11] (some 12)),0),((.full [10,11] (some 14)),0),((.full [10,11] (some 16)),0),((.full [10,11] (some 18)),0),((.full [10,12] none),0),((.full [10,12] (some 0)),0),((.full [10,12] (some 2)),0),((.full [10,12] (some 4)),0),((.full [10,12] (some 6)),0),((.full [10,12] (some 8)),0),((.full [10,12] (some 10)),0),((.full [10,12] (some 12)),0),((.full [10,12] (some 14)),0),((.full [10,12] (some 16)),0),((.full [10,12] (some 18)),0),((.full [10,13] none),0),((.full [10,13] (some 0)),0),((.full [10,13] (some 2)),0),((.full [10,13] (some 4)),0),((.full [10,13] (some 6)),0),((.full [10,13] (some 8)),0),((.full [10,13] (some 10)),0),((.full [10,13] (some 12)),0),((.full [10,13] (some 14)),0),((.full [10,13] (some 16)),0),((.full [10,13] (some 18)),0),((.full [10,14] none),0),((.full [10,14] (some 0)),0),((.full [10,14] (some 2)),0),((.full [10,14] (some 4)),0),((.full [10,14] (some 6)),0),((.full [10,14] (some 8)),0),((.full [10,14] (some 10)),0),((.full [10,14] (some 12)),0),((.full [10,14] (some 14)),0),((.full [10,14] (some 16)),0),((.full [10,14] (some 18)),0),((.full [10,15] none),0),((.full [10,15] (some 0)),0),((.full [10,15] (some 2)),0),((.full [10,15] (some 4)),0),((.full [10,15] (some 6)),0),((.full [10,15] (some 8)),0),((.full [10,15] (some 10)),0),((.full [10,15] (some 12)),0),((.full [10,15] (some 14)),0),((.full [10,15] (some 16)),0),((.full [10,15] (some 18)),0),((.full [10,16] none),0),((.full [10,16] (some 0)),0),((.full [10,16] (some 2)),0),((.full [10,16] (some 4)),0),((.full [10,16] (some 6)),0),((.full [10,16] (some 8)),0),((.full [10,16] (some 10)),0),((.full [10,16] (some 12)),0),((.full [10,16] (some 14)),0),((.full [10,16] (some 16)),0)]

private theorem prefix_check_2_38 :
    inputChunk_2_38.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_38.map Prod.fst = inputChunk_2_38 := by decide
  have hh := rows_cover inputRows_2_38 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_38, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_38

private def inputChunk_2_39 : List CausalView := [(.full [10,16] (some 18)),(.full [10,17] none),(.full [10,17] (some 0)),(.full [10,17] (some 2)),(.full [10,17] (some 4)),(.full [10,17] (some 6)),(.full [10,17] (some 8)),(.full [10,17] (some 10)),(.full [10,17] (some 12)),(.full [10,17] (some 14)),(.full [10,17] (some 16)),(.full [10,17] (some 18)),(.full [10,18] none),(.full [10,18] (some 0)),(.full [10,18] (some 2)),(.full [10,18] (some 4)),(.full [10,18] (some 6)),(.full [10,18] (some 8)),(.full [10,18] (some 10)),(.full [10,18] (some 12)),(.full [10,18] (some 14)),(.full [10,18] (some 16)),(.full [10,18] (some 18)),(.full [11,0] none),(.full [11,0] (some 0)),(.full [11,0] (some 2)),(.full [11,0] (some 4)),(.full [11,0] (some 6)),(.full [11,0] (some 8)),(.full [11,0] (some 10)),(.full [11,0] (some 12)),(.full [11,0] (some 14)),(.full [11,0] (some 16)),(.full [11,0] (some 18)),(.full [11,1] none),(.full [11,1] (some 0)),(.full [11,1] (some 2)),(.full [11,1] (some 4)),(.full [11,1] (some 6)),(.full [11,1] (some 8)),(.full [11,1] (some 10)),(.full [11,1] (some 12)),(.full [11,1] (some 14)),(.full [11,1] (some 16)),(.full [11,1] (some 18)),(.full [11,2] none),(.full [11,2] (some 0)),(.full [11,2] (some 2)),(.full [11,2] (some 4)),(.full [11,2] (some 6)),(.full [11,2] (some 8)),(.full [11,2] (some 10)),(.full [11,2] (some 12)),(.full [11,2] (some 14)),(.full [11,2] (some 16)),(.full [11,2] (some 18)),(.full [11,3] none),(.full [11,3] (some 0)),(.full [11,3] (some 2)),(.full [11,3] (some 4)),(.full [11,3] (some 6)),(.full [11,3] (some 8)),(.full [11,3] (some 10)),(.full [11,3] (some 12))]

private def inputRows_2_39 : List (CausalView × Nat) := [((.full [10,16] (some 18)),0),((.full [10,17] none),0),((.full [10,17] (some 0)),0),((.full [10,17] (some 2)),0),((.full [10,17] (some 4)),0),((.full [10,17] (some 6)),0),((.full [10,17] (some 8)),0),((.full [10,17] (some 10)),0),((.full [10,17] (some 12)),0),((.full [10,17] (some 14)),0),((.full [10,17] (some 16)),0),((.full [10,17] (some 18)),0),((.full [10,18] none),0),((.full [10,18] (some 0)),0),((.full [10,18] (some 2)),0),((.full [10,18] (some 4)),0),((.full [10,18] (some 6)),0),((.full [10,18] (some 8)),0),((.full [10,18] (some 10)),0),((.full [10,18] (some 12)),0),((.full [10,18] (some 14)),0),((.full [10,18] (some 16)),0),((.full [10,18] (some 18)),0),((.full [11,0] none),0),((.full [11,0] (some 0)),0),((.full [11,0] (some 2)),0),((.full [11,0] (some 4)),0),((.full [11,0] (some 6)),0),((.full [11,0] (some 8)),0),((.full [11,0] (some 10)),0),((.full [11,0] (some 12)),0),((.full [11,0] (some 14)),0),((.full [11,0] (some 16)),0),((.full [11,0] (some 18)),0),((.full [11,1] none),0),((.full [11,1] (some 0)),0),((.full [11,1] (some 2)),0),((.full [11,1] (some 4)),0),((.full [11,1] (some 6)),0),((.full [11,1] (some 8)),0),((.full [11,1] (some 10)),0),((.full [11,1] (some 12)),0),((.full [11,1] (some 14)),0),((.full [11,1] (some 16)),0),((.full [11,1] (some 18)),0),((.full [11,2] none),0),((.full [11,2] (some 0)),0),((.full [11,2] (some 2)),0),((.full [11,2] (some 4)),0),((.full [11,2] (some 6)),0),((.full [11,2] (some 8)),0),((.full [11,2] (some 10)),0),((.full [11,2] (some 12)),0),((.full [11,2] (some 14)),0),((.full [11,2] (some 16)),0),((.full [11,2] (some 18)),0),((.full [11,3] none),0),((.full [11,3] (some 0)),0),((.full [11,3] (some 2)),0),((.full [11,3] (some 4)),0),((.full [11,3] (some 6)),0),((.full [11,3] (some 8)),0),((.full [11,3] (some 10)),0),((.full [11,3] (some 12)),0)]

private theorem prefix_check_2_39 :
    inputChunk_2_39.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_39.map Prod.fst = inputChunk_2_39 := by decide
  have hh := rows_cover inputRows_2_39 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_39, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_39

private def inputChunk_2_40 : List CausalView := [(.full [11,3] (some 14)),(.full [11,3] (some 16)),(.full [11,3] (some 18)),(.full [11,4] none),(.full [11,4] (some 0)),(.full [11,4] (some 2)),(.full [11,4] (some 4)),(.full [11,4] (some 6)),(.full [11,4] (some 8)),(.full [11,4] (some 10)),(.full [11,4] (some 12)),(.full [11,4] (some 14)),(.full [11,4] (some 16)),(.full [11,4] (some 18)),(.full [11,5] none),(.full [11,5] (some 0)),(.full [11,5] (some 2)),(.full [11,5] (some 4)),(.full [11,5] (some 6)),(.full [11,5] (some 8)),(.full [11,5] (some 10)),(.full [11,5] (some 12)),(.full [11,5] (some 14)),(.full [11,5] (some 16)),(.full [11,5] (some 18)),(.full [11,6] none),(.full [11,6] (some 0)),(.full [11,6] (some 2)),(.full [11,6] (some 4)),(.full [11,6] (some 6)),(.full [11,6] (some 8)),(.full [11,6] (some 10)),(.full [11,6] (some 12)),(.full [11,6] (some 14)),(.full [11,6] (some 16)),(.full [11,6] (some 18)),(.full [11,7] none),(.full [11,7] (some 0)),(.full [11,7] (some 2)),(.full [11,7] (some 4)),(.full [11,7] (some 6)),(.full [11,7] (some 8)),(.full [11,7] (some 10)),(.full [11,7] (some 12)),(.full [11,7] (some 14)),(.full [11,7] (some 16)),(.full [11,7] (some 18)),(.full [11,8] none),(.full [11,8] (some 0)),(.full [11,8] (some 2)),(.full [11,8] (some 4)),(.full [11,8] (some 6)),(.full [11,8] (some 8)),(.full [11,8] (some 10)),(.full [11,8] (some 12)),(.full [11,8] (some 14)),(.full [11,8] (some 16)),(.full [11,8] (some 18)),(.full [11,9] none),(.full [11,9] (some 0)),(.full [11,9] (some 2)),(.full [11,9] (some 4)),(.full [11,9] (some 6)),(.full [11,9] (some 8))]

private def inputRows_2_40 : List (CausalView × Nat) := [((.full [11,3] (some 14)),0),((.full [11,3] (some 16)),0),((.full [11,3] (some 18)),0),((.full [11,4] none),0),((.full [11,4] (some 0)),0),((.full [11,4] (some 2)),0),((.full [11,4] (some 4)),0),((.full [11,4] (some 6)),0),((.full [11,4] (some 8)),0),((.full [11,4] (some 10)),0),((.full [11,4] (some 12)),0),((.full [11,4] (some 14)),0),((.full [11,4] (some 16)),0),((.full [11,4] (some 18)),0),((.full [11,5] none),0),((.full [11,5] (some 0)),0),((.full [11,5] (some 2)),0),((.full [11,5] (some 4)),0),((.full [11,5] (some 6)),0),((.full [11,5] (some 8)),0),((.full [11,5] (some 10)),0),((.full [11,5] (some 12)),0),((.full [11,5] (some 14)),0),((.full [11,5] (some 16)),0),((.full [11,5] (some 18)),0),((.full [11,6] none),0),((.full [11,6] (some 0)),0),((.full [11,6] (some 2)),0),((.full [11,6] (some 4)),0),((.full [11,6] (some 6)),0),((.full [11,6] (some 8)),0),((.full [11,6] (some 10)),0),((.full [11,6] (some 12)),0),((.full [11,6] (some 14)),0),((.full [11,6] (some 16)),0),((.full [11,6] (some 18)),0),((.full [11,7] none),0),((.full [11,7] (some 0)),0),((.full [11,7] (some 2)),0),((.full [11,7] (some 4)),0),((.full [11,7] (some 6)),0),((.full [11,7] (some 8)),0),((.full [11,7] (some 10)),0),((.full [11,7] (some 12)),0),((.full [11,7] (some 14)),0),((.full [11,7] (some 16)),0),((.full [11,7] (some 18)),0),((.full [11,8] none),0),((.full [11,8] (some 0)),0),((.full [11,8] (some 2)),0),((.full [11,8] (some 4)),0),((.full [11,8] (some 6)),0),((.full [11,8] (some 8)),0),((.full [11,8] (some 10)),0),((.full [11,8] (some 12)),0),((.full [11,8] (some 14)),0),((.full [11,8] (some 16)),0),((.full [11,8] (some 18)),0),((.full [11,9] none),0),((.full [11,9] (some 0)),0),((.full [11,9] (some 2)),0),((.full [11,9] (some 4)),0),((.full [11,9] (some 6)),0),((.full [11,9] (some 8)),0)]

private theorem prefix_check_2_40 :
    inputChunk_2_40.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_40.map Prod.fst = inputChunk_2_40 := by decide
  have hh := rows_cover inputRows_2_40 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_40, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_40

private def inputChunk_2_41 : List CausalView := [(.full [11,9] (some 10)),(.full [11,9] (some 12)),(.full [11,9] (some 14)),(.full [11,9] (some 16)),(.full [11,9] (some 18)),(.full [11,10] none),(.full [11,10] (some 0)),(.full [11,10] (some 2)),(.full [11,10] (some 4)),(.full [11,10] (some 6)),(.full [11,10] (some 8)),(.full [11,10] (some 10)),(.full [11,10] (some 12)),(.full [11,10] (some 14)),(.full [11,10] (some 16)),(.full [11,10] (some 18)),(.full [11,11] none),(.full [11,11] (some 0)),(.full [11,11] (some 2)),(.full [11,11] (some 4)),(.full [11,11] (some 6)),(.full [11,11] (some 8)),(.full [11,11] (some 10)),(.full [11,11] (some 12)),(.full [11,11] (some 14)),(.full [11,11] (some 16)),(.full [11,11] (some 18)),(.full [11,12] none),(.full [11,12] (some 0)),(.full [11,12] (some 2)),(.full [11,12] (some 4)),(.full [11,12] (some 6)),(.full [11,12] (some 8)),(.full [11,12] (some 10)),(.full [11,12] (some 12)),(.full [11,12] (some 14)),(.full [11,12] (some 16)),(.full [11,12] (some 18)),(.full [11,13] none),(.full [11,13] (some 0)),(.full [11,13] (some 2)),(.full [11,13] (some 4)),(.full [11,13] (some 6)),(.full [11,13] (some 8)),(.full [11,13] (some 10)),(.full [11,13] (some 12)),(.full [11,13] (some 14)),(.full [11,13] (some 16)),(.full [11,13] (some 18)),(.full [11,14] none),(.full [11,14] (some 0)),(.full [11,14] (some 2)),(.full [11,14] (some 4)),(.full [11,14] (some 6)),(.full [11,14] (some 8)),(.full [11,14] (some 10)),(.full [11,14] (some 12)),(.full [11,14] (some 14)),(.full [11,14] (some 16)),(.full [11,14] (some 18)),(.full [11,15] none),(.full [11,15] (some 0)),(.full [11,15] (some 2)),(.full [11,15] (some 4))]

private def inputRows_2_41 : List (CausalView × Nat) := [((.full [11,9] (some 10)),0),((.full [11,9] (some 12)),0),((.full [11,9] (some 14)),0),((.full [11,9] (some 16)),0),((.full [11,9] (some 18)),0),((.full [11,10] none),0),((.full [11,10] (some 0)),0),((.full [11,10] (some 2)),0),((.full [11,10] (some 4)),0),((.full [11,10] (some 6)),0),((.full [11,10] (some 8)),0),((.full [11,10] (some 10)),0),((.full [11,10] (some 12)),0),((.full [11,10] (some 14)),0),((.full [11,10] (some 16)),0),((.full [11,10] (some 18)),0),((.full [11,11] none),0),((.full [11,11] (some 0)),0),((.full [11,11] (some 2)),0),((.full [11,11] (some 4)),0),((.full [11,11] (some 6)),0),((.full [11,11] (some 8)),0),((.full [11,11] (some 10)),0),((.full [11,11] (some 12)),0),((.full [11,11] (some 14)),0),((.full [11,11] (some 16)),0),((.full [11,11] (some 18)),0),((.full [11,12] none),0),((.full [11,12] (some 0)),0),((.full [11,12] (some 2)),0),((.full [11,12] (some 4)),0),((.full [11,12] (some 6)),0),((.full [11,12] (some 8)),0),((.full [11,12] (some 10)),0),((.full [11,12] (some 12)),0),((.full [11,12] (some 14)),0),((.full [11,12] (some 16)),0),((.full [11,12] (some 18)),0),((.full [11,13] none),0),((.full [11,13] (some 0)),0),((.full [11,13] (some 2)),0),((.full [11,13] (some 4)),0),((.full [11,13] (some 6)),0),((.full [11,13] (some 8)),0),((.full [11,13] (some 10)),0),((.full [11,13] (some 12)),0),((.full [11,13] (some 14)),0),((.full [11,13] (some 16)),0),((.full [11,13] (some 18)),0),((.full [11,14] none),0),((.full [11,14] (some 0)),0),((.full [11,14] (some 2)),0),((.full [11,14] (some 4)),0),((.full [11,14] (some 6)),0),((.full [11,14] (some 8)),0),((.full [11,14] (some 10)),0),((.full [11,14] (some 12)),0),((.full [11,14] (some 14)),0),((.full [11,14] (some 16)),0),((.full [11,14] (some 18)),0),((.full [11,15] none),0),((.full [11,15] (some 0)),0),((.full [11,15] (some 2)),0),((.full [11,15] (some 4)),0)]

private theorem prefix_check_2_41 :
    inputChunk_2_41.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_41.map Prod.fst = inputChunk_2_41 := by decide
  have hh := rows_cover inputRows_2_41 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_41, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_41

private def inputChunk_2_42 : List CausalView := [(.full [11,15] (some 6)),(.full [11,15] (some 8)),(.full [11,15] (some 10)),(.full [11,15] (some 12)),(.full [11,15] (some 14)),(.full [11,15] (some 16)),(.full [11,15] (some 18)),(.full [11,16] none),(.full [11,16] (some 0)),(.full [11,16] (some 2)),(.full [11,16] (some 4)),(.full [11,16] (some 6)),(.full [11,16] (some 8)),(.full [11,16] (some 10)),(.full [11,16] (some 12)),(.full [11,16] (some 14)),(.full [11,16] (some 16)),(.full [11,16] (some 18)),(.full [11,17] none),(.full [11,17] (some 0)),(.full [11,17] (some 2)),(.full [11,17] (some 4)),(.full [11,17] (some 6)),(.full [11,17] (some 8)),(.full [11,17] (some 10)),(.full [11,17] (some 12)),(.full [11,17] (some 14)),(.full [11,17] (some 16)),(.full [11,17] (some 18)),(.full [11,18] none),(.full [11,18] (some 0)),(.full [11,18] (some 2)),(.full [11,18] (some 4)),(.full [11,18] (some 6)),(.full [11,18] (some 8)),(.full [11,18] (some 10)),(.full [11,18] (some 12)),(.full [11,18] (some 14)),(.full [11,18] (some 16)),(.full [11,18] (some 18)),(.full [12,0] none),(.full [12,0] (some 0)),(.full [12,0] (some 2)),(.full [12,0] (some 4)),(.full [12,0] (some 6)),(.full [12,0] (some 8)),(.full [12,0] (some 10)),(.full [12,0] (some 12)),(.full [12,0] (some 14)),(.full [12,0] (some 16)),(.full [12,0] (some 18)),(.full [12,1] none),(.full [12,1] (some 0)),(.full [12,1] (some 2)),(.full [12,1] (some 4)),(.full [12,1] (some 6)),(.full [12,1] (some 8)),(.full [12,1] (some 10)),(.full [12,1] (some 12)),(.full [12,1] (some 14)),(.full [12,1] (some 16)),(.full [12,1] (some 18)),(.full [12,2] none),(.full [12,2] (some 0))]

private def inputRows_2_42 : List (CausalView × Nat) := [((.full [11,15] (some 6)),0),((.full [11,15] (some 8)),0),((.full [11,15] (some 10)),0),((.full [11,15] (some 12)),0),((.full [11,15] (some 14)),0),((.full [11,15] (some 16)),0),((.full [11,15] (some 18)),0),((.full [11,16] none),0),((.full [11,16] (some 0)),0),((.full [11,16] (some 2)),0),((.full [11,16] (some 4)),0),((.full [11,16] (some 6)),0),((.full [11,16] (some 8)),0),((.full [11,16] (some 10)),0),((.full [11,16] (some 12)),0),((.full [11,16] (some 14)),0),((.full [11,16] (some 16)),0),((.full [11,16] (some 18)),0),((.full [11,17] none),0),((.full [11,17] (some 0)),0),((.full [11,17] (some 2)),0),((.full [11,17] (some 4)),0),((.full [11,17] (some 6)),0),((.full [11,17] (some 8)),0),((.full [11,17] (some 10)),0),((.full [11,17] (some 12)),0),((.full [11,17] (some 14)),0),((.full [11,17] (some 16)),0),((.full [11,17] (some 18)),0),((.full [11,18] none),0),((.full [11,18] (some 0)),0),((.full [11,18] (some 2)),0),((.full [11,18] (some 4)),0),((.full [11,18] (some 6)),0),((.full [11,18] (some 8)),0),((.full [11,18] (some 10)),0),((.full [11,18] (some 12)),0),((.full [11,18] (some 14)),0),((.full [11,18] (some 16)),0),((.full [11,18] (some 18)),0),((.full [12,0] none),0),((.full [12,0] (some 0)),0),((.full [12,0] (some 2)),0),((.full [12,0] (some 4)),0),((.full [12,0] (some 6)),0),((.full [12,0] (some 8)),0),((.full [12,0] (some 10)),0),((.full [12,0] (some 12)),0),((.full [12,0] (some 14)),0),((.full [12,0] (some 16)),0),((.full [12,0] (some 18)),0),((.full [12,1] none),0),((.full [12,1] (some 0)),0),((.full [12,1] (some 2)),0),((.full [12,1] (some 4)),0),((.full [12,1] (some 6)),0),((.full [12,1] (some 8)),0),((.full [12,1] (some 10)),0),((.full [12,1] (some 12)),0),((.full [12,1] (some 14)),0),((.full [12,1] (some 16)),0),((.full [12,1] (some 18)),0),((.full [12,2] none),0),((.full [12,2] (some 0)),0)]

private theorem prefix_check_2_42 :
    inputChunk_2_42.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_42.map Prod.fst = inputChunk_2_42 := by decide
  have hh := rows_cover inputRows_2_42 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_42, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_42

private def inputChunk_2_43 : List CausalView := [(.full [12,2] (some 2)),(.full [12,2] (some 4)),(.full [12,2] (some 6)),(.full [12,2] (some 8)),(.full [12,2] (some 10)),(.full [12,2] (some 12)),(.full [12,2] (some 14)),(.full [12,2] (some 16)),(.full [12,2] (some 18)),(.full [12,3] none),(.full [12,3] (some 0)),(.full [12,3] (some 2)),(.full [12,3] (some 4)),(.full [12,3] (some 6)),(.full [12,3] (some 8)),(.full [12,3] (some 10)),(.full [12,3] (some 12)),(.full [12,3] (some 14)),(.full [12,3] (some 16)),(.full [12,3] (some 18)),(.full [12,4] none),(.full [12,4] (some 0)),(.full [12,4] (some 2)),(.full [12,4] (some 4)),(.full [12,4] (some 6)),(.full [12,4] (some 8)),(.full [12,4] (some 10)),(.full [12,4] (some 12)),(.full [12,4] (some 14)),(.full [12,4] (some 16)),(.full [12,4] (some 18)),(.full [12,5] none),(.full [12,5] (some 0)),(.full [12,5] (some 2)),(.full [12,5] (some 4)),(.full [12,5] (some 6)),(.full [12,5] (some 8)),(.full [12,5] (some 10)),(.full [12,5] (some 12)),(.full [12,5] (some 14)),(.full [12,5] (some 16)),(.full [12,5] (some 18)),(.full [12,6] none),(.full [12,6] (some 0)),(.full [12,6] (some 2)),(.full [12,6] (some 4)),(.full [12,6] (some 6)),(.full [12,6] (some 8)),(.full [12,6] (some 10)),(.full [12,6] (some 12)),(.full [12,6] (some 14)),(.full [12,6] (some 16)),(.full [12,6] (some 18)),(.full [12,7] none),(.full [12,7] (some 0)),(.full [12,7] (some 2)),(.full [12,7] (some 4)),(.full [12,7] (some 6)),(.full [12,7] (some 8)),(.full [12,7] (some 10)),(.full [12,7] (some 12)),(.full [12,7] (some 14)),(.full [12,7] (some 16)),(.full [12,7] (some 18))]

private def inputRows_2_43 : List (CausalView × Nat) := [((.full [12,2] (some 2)),0),((.full [12,2] (some 4)),0),((.full [12,2] (some 6)),0),((.full [12,2] (some 8)),0),((.full [12,2] (some 10)),0),((.full [12,2] (some 12)),0),((.full [12,2] (some 14)),0),((.full [12,2] (some 16)),0),((.full [12,2] (some 18)),0),((.full [12,3] none),0),((.full [12,3] (some 0)),0),((.full [12,3] (some 2)),0),((.full [12,3] (some 4)),0),((.full [12,3] (some 6)),0),((.full [12,3] (some 8)),0),((.full [12,3] (some 10)),0),((.full [12,3] (some 12)),0),((.full [12,3] (some 14)),0),((.full [12,3] (some 16)),0),((.full [12,3] (some 18)),0),((.full [12,4] none),0),((.full [12,4] (some 0)),0),((.full [12,4] (some 2)),0),((.full [12,4] (some 4)),0),((.full [12,4] (some 6)),0),((.full [12,4] (some 8)),0),((.full [12,4] (some 10)),0),((.full [12,4] (some 12)),0),((.full [12,4] (some 14)),0),((.full [12,4] (some 16)),0),((.full [12,4] (some 18)),0),((.full [12,5] none),0),((.full [12,5] (some 0)),0),((.full [12,5] (some 2)),0),((.full [12,5] (some 4)),0),((.full [12,5] (some 6)),0),((.full [12,5] (some 8)),0),((.full [12,5] (some 10)),0),((.full [12,5] (some 12)),0),((.full [12,5] (some 14)),0),((.full [12,5] (some 16)),0),((.full [12,5] (some 18)),0),((.full [12,6] none),0),((.full [12,6] (some 0)),0),((.full [12,6] (some 2)),0),((.full [12,6] (some 4)),0),((.full [12,6] (some 6)),0),((.full [12,6] (some 8)),0),((.full [12,6] (some 10)),0),((.full [12,6] (some 12)),0),((.full [12,6] (some 14)),0),((.full [12,6] (some 16)),0),((.full [12,6] (some 18)),0),((.full [12,7] none),0),((.full [12,7] (some 0)),0),((.full [12,7] (some 2)),0),((.full [12,7] (some 4)),0),((.full [12,7] (some 6)),0),((.full [12,7] (some 8)),0),((.full [12,7] (some 10)),0),((.full [12,7] (some 12)),0),((.full [12,7] (some 14)),0),((.full [12,7] (some 16)),0),((.full [12,7] (some 18)),0)]

private theorem prefix_check_2_43 :
    inputChunk_2_43.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_43.map Prod.fst = inputChunk_2_43 := by decide
  have hh := rows_cover inputRows_2_43 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_43, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_43

private def inputChunk_2_44 : List CausalView := [(.full [12,8] none),(.full [12,8] (some 0)),(.full [12,8] (some 2)),(.full [12,8] (some 4)),(.full [12,8] (some 6)),(.full [12,8] (some 8)),(.full [12,8] (some 10)),(.full [12,8] (some 12)),(.full [12,8] (some 14)),(.full [12,8] (some 16)),(.full [12,8] (some 18)),(.full [12,9] none),(.full [12,9] (some 0)),(.full [12,9] (some 2)),(.full [12,9] (some 4)),(.full [12,9] (some 6)),(.full [12,9] (some 8)),(.full [12,9] (some 10)),(.full [12,9] (some 12)),(.full [12,9] (some 14)),(.full [12,9] (some 16)),(.full [12,9] (some 18)),(.full [12,10] none),(.full [12,10] (some 0)),(.full [12,10] (some 2)),(.full [12,10] (some 4)),(.full [12,10] (some 6)),(.full [12,10] (some 8)),(.full [12,10] (some 10)),(.full [12,10] (some 12)),(.full [12,10] (some 14)),(.full [12,10] (some 16)),(.full [12,10] (some 18)),(.full [12,11] none),(.full [12,11] (some 0)),(.full [12,11] (some 2)),(.full [12,11] (some 4)),(.full [12,11] (some 6)),(.full [12,11] (some 8)),(.full [12,11] (some 10)),(.full [12,11] (some 12)),(.full [12,11] (some 14)),(.full [12,11] (some 16)),(.full [12,11] (some 18)),(.full [12,12] none),(.full [12,12] (some 0)),(.full [12,12] (some 2)),(.full [12,12] (some 4)),(.full [12,12] (some 6)),(.full [12,12] (some 8)),(.full [12,12] (some 10)),(.full [12,12] (some 12)),(.full [12,12] (some 14)),(.full [12,12] (some 16)),(.full [12,12] (some 18)),(.full [12,13] none),(.full [12,13] (some 0)),(.full [12,13] (some 2)),(.full [12,13] (some 4)),(.full [12,13] (some 6)),(.full [12,13] (some 8)),(.full [12,13] (some 10)),(.full [12,13] (some 12)),(.full [12,13] (some 14))]

private def inputRows_2_44 : List (CausalView × Nat) := [((.full [12,8] none),0),((.full [12,8] (some 0)),0),((.full [12,8] (some 2)),0),((.full [12,8] (some 4)),0),((.full [12,8] (some 6)),0),((.full [12,8] (some 8)),0),((.full [12,8] (some 10)),0),((.full [12,8] (some 12)),0),((.full [12,8] (some 14)),0),((.full [12,8] (some 16)),0),((.full [12,8] (some 18)),0),((.full [12,9] none),0),((.full [12,9] (some 0)),0),((.full [12,9] (some 2)),0),((.full [12,9] (some 4)),0),((.full [12,9] (some 6)),0),((.full [12,9] (some 8)),0),((.full [12,9] (some 10)),0),((.full [12,9] (some 12)),0),((.full [12,9] (some 14)),0),((.full [12,9] (some 16)),0),((.full [12,9] (some 18)),0),((.full [12,10] none),0),((.full [12,10] (some 0)),0),((.full [12,10] (some 2)),0),((.full [12,10] (some 4)),0),((.full [12,10] (some 6)),0),((.full [12,10] (some 8)),0),((.full [12,10] (some 10)),0),((.full [12,10] (some 12)),0),((.full [12,10] (some 14)),0),((.full [12,10] (some 16)),0),((.full [12,10] (some 18)),0),((.full [12,11] none),0),((.full [12,11] (some 0)),0),((.full [12,11] (some 2)),0),((.full [12,11] (some 4)),0),((.full [12,11] (some 6)),0),((.full [12,11] (some 8)),0),((.full [12,11] (some 10)),0),((.full [12,11] (some 12)),0),((.full [12,11] (some 14)),0),((.full [12,11] (some 16)),0),((.full [12,11] (some 18)),0),((.full [12,12] none),0),((.full [12,12] (some 0)),0),((.full [12,12] (some 2)),0),((.full [12,12] (some 4)),0),((.full [12,12] (some 6)),0),((.full [12,12] (some 8)),0),((.full [12,12] (some 10)),0),((.full [12,12] (some 12)),0),((.full [12,12] (some 14)),0),((.full [12,12] (some 16)),0),((.full [12,12] (some 18)),0),((.full [12,13] none),0),((.full [12,13] (some 0)),0),((.full [12,13] (some 2)),0),((.full [12,13] (some 4)),0),((.full [12,13] (some 6)),0),((.full [12,13] (some 8)),0),((.full [12,13] (some 10)),0),((.full [12,13] (some 12)),0),((.full [12,13] (some 14)),0)]

private theorem prefix_check_2_44 :
    inputChunk_2_44.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_44.map Prod.fst = inputChunk_2_44 := by decide
  have hh := rows_cover inputRows_2_44 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_44, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_44

private def inputChunk_2_45 : List CausalView := [(.full [12,13] (some 16)),(.full [12,13] (some 18)),(.full [12,14] none),(.full [12,14] (some 0)),(.full [12,14] (some 2)),(.full [12,14] (some 4)),(.full [12,14] (some 6)),(.full [12,14] (some 8)),(.full [12,14] (some 10)),(.full [12,14] (some 12)),(.full [12,14] (some 14)),(.full [12,14] (some 16)),(.full [12,14] (some 18)),(.full [12,15] none),(.full [12,15] (some 0)),(.full [12,15] (some 2)),(.full [12,15] (some 4)),(.full [12,15] (some 6)),(.full [12,15] (some 8)),(.full [12,15] (some 10)),(.full [12,15] (some 12)),(.full [12,15] (some 14)),(.full [12,15] (some 16)),(.full [12,15] (some 18)),(.full [12,16] none),(.full [12,16] (some 0)),(.full [12,16] (some 2)),(.full [12,16] (some 4)),(.full [12,16] (some 6)),(.full [12,16] (some 8)),(.full [12,16] (some 10)),(.full [12,16] (some 12)),(.full [12,16] (some 14)),(.full [12,16] (some 16)),(.full [12,16] (some 18)),(.full [12,17] none),(.full [12,17] (some 0)),(.full [12,17] (some 2)),(.full [12,17] (some 4)),(.full [12,17] (some 6)),(.full [12,17] (some 8)),(.full [12,17] (some 10)),(.full [12,17] (some 12)),(.full [12,17] (some 14)),(.full [12,17] (some 16)),(.full [12,17] (some 18)),(.full [12,18] none),(.full [12,18] (some 0)),(.full [12,18] (some 2)),(.full [12,18] (some 4)),(.full [12,18] (some 6)),(.full [12,18] (some 8)),(.full [12,18] (some 10)),(.full [12,18] (some 12)),(.full [12,18] (some 14)),(.full [12,18] (some 16)),(.full [12,18] (some 18)),(.full [13,0] none),(.full [13,0] (some 0)),(.full [13,0] (some 2)),(.full [13,0] (some 4)),(.full [13,0] (some 6)),(.full [13,0] (some 8)),(.full [13,0] (some 10))]

private def inputRows_2_45 : List (CausalView × Nat) := [((.full [12,13] (some 16)),0),((.full [12,13] (some 18)),0),((.full [12,14] none),0),((.full [12,14] (some 0)),0),((.full [12,14] (some 2)),0),((.full [12,14] (some 4)),0),((.full [12,14] (some 6)),0),((.full [12,14] (some 8)),0),((.full [12,14] (some 10)),0),((.full [12,14] (some 12)),0),((.full [12,14] (some 14)),0),((.full [12,14] (some 16)),0),((.full [12,14] (some 18)),0),((.full [12,15] none),0),((.full [12,15] (some 0)),0),((.full [12,15] (some 2)),0),((.full [12,15] (some 4)),0),((.full [12,15] (some 6)),0),((.full [12,15] (some 8)),0),((.full [12,15] (some 10)),0),((.full [12,15] (some 12)),0),((.full [12,15] (some 14)),0),((.full [12,15] (some 16)),0),((.full [12,15] (some 18)),0),((.full [12,16] none),0),((.full [12,16] (some 0)),0),((.full [12,16] (some 2)),0),((.full [12,16] (some 4)),0),((.full [12,16] (some 6)),0),((.full [12,16] (some 8)),0),((.full [12,16] (some 10)),0),((.full [12,16] (some 12)),0),((.full [12,16] (some 14)),0),((.full [12,16] (some 16)),0),((.full [12,16] (some 18)),0),((.full [12,17] none),0),((.full [12,17] (some 0)),0),((.full [12,17] (some 2)),0),((.full [12,17] (some 4)),0),((.full [12,17] (some 6)),0),((.full [12,17] (some 8)),0),((.full [12,17] (some 10)),0),((.full [12,17] (some 12)),0),((.full [12,17] (some 14)),0),((.full [12,17] (some 16)),0),((.full [12,17] (some 18)),0),((.full [12,18] none),0),((.full [12,18] (some 0)),0),((.full [12,18] (some 2)),0),((.full [12,18] (some 4)),0),((.full [12,18] (some 6)),0),((.full [12,18] (some 8)),0),((.full [12,18] (some 10)),0),((.full [12,18] (some 12)),0),((.full [12,18] (some 14)),0),((.full [12,18] (some 16)),0),((.full [12,18] (some 18)),0),((.full [13,0] none),0),((.full [13,0] (some 0)),0),((.full [13,0] (some 2)),0),((.full [13,0] (some 4)),0),((.full [13,0] (some 6)),0),((.full [13,0] (some 8)),0),((.full [13,0] (some 10)),1)]

private theorem prefix_check_2_45 :
    inputChunk_2_45.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_45.map Prod.fst = inputChunk_2_45 := by decide
  have hh := rows_cover inputRows_2_45 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_45, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_45

private def inputChunk_2_46 : List CausalView := [(.full [13,0] (some 12)),(.full [13,0] (some 14)),(.full [13,0] (some 16)),(.full [13,0] (some 18)),(.full [13,1] none),(.full [13,1] (some 0)),(.full [13,1] (some 2)),(.full [13,1] (some 4)),(.full [13,1] (some 6)),(.full [13,1] (some 8)),(.full [13,1] (some 10)),(.full [13,1] (some 12)),(.full [13,1] (some 14)),(.full [13,1] (some 16)),(.full [13,1] (some 18)),(.full [13,2] none),(.full [13,2] (some 0)),(.full [13,2] (some 2)),(.full [13,2] (some 4)),(.full [13,2] (some 6)),(.full [13,2] (some 8)),(.full [13,2] (some 10)),(.full [13,2] (some 12)),(.full [13,2] (some 14)),(.full [13,2] (some 16)),(.full [13,2] (some 18)),(.full [13,3] none),(.full [13,3] (some 0)),(.full [13,3] (some 2)),(.full [13,3] (some 4)),(.full [13,3] (some 6)),(.full [13,3] (some 8)),(.full [13,3] (some 10)),(.full [13,3] (some 12)),(.full [13,3] (some 14)),(.full [13,3] (some 16)),(.full [13,3] (some 18)),(.full [13,4] none),(.full [13,4] (some 0)),(.full [13,4] (some 2)),(.full [13,4] (some 4)),(.full [13,4] (some 6)),(.full [13,4] (some 8)),(.full [13,4] (some 10)),(.full [13,4] (some 12)),(.full [13,4] (some 14)),(.full [13,4] (some 16)),(.full [13,4] (some 18)),(.full [13,5] none),(.full [13,5] (some 0)),(.full [13,5] (some 2)),(.full [13,5] (some 4)),(.full [13,5] (some 6)),(.full [13,5] (some 8)),(.full [13,5] (some 10)),(.full [13,5] (some 12)),(.full [13,5] (some 14)),(.full [13,5] (some 16)),(.full [13,5] (some 18)),(.full [13,6] none),(.full [13,6] (some 0)),(.full [13,6] (some 2)),(.full [13,6] (some 4)),(.full [13,6] (some 6))]

private def inputRows_2_46 : List (CausalView × Nat) := [((.full [13,0] (some 12)),1),((.full [13,0] (some 14)),1),((.full [13,0] (some 16)),1),((.full [13,0] (some 18)),1),((.full [13,1] none),2),((.full [13,1] (some 0)),3),((.full [13,1] (some 2)),3),((.full [13,1] (some 4)),3),((.full [13,1] (some 6)),3),((.full [13,1] (some 8)),3),((.full [13,1] (some 10)),4),((.full [13,1] (some 12)),4),((.full [13,1] (some 14)),4),((.full [13,1] (some 16)),4),((.full [13,1] (some 18)),4),((.full [13,2] none),2),((.full [13,2] (some 0)),5),((.full [13,2] (some 2)),5),((.full [13,2] (some 4)),5),((.full [13,2] (some 6)),5),((.full [13,2] (some 8)),5),((.full [13,2] (some 10)),6),((.full [13,2] (some 12)),6),((.full [13,2] (some 14)),6),((.full [13,2] (some 16)),6),((.full [13,2] (some 18)),6),((.full [13,3] none),7),((.full [13,3] (some 0)),8),((.full [13,3] (some 2)),8),((.full [13,3] (some 4)),8),((.full [13,3] (some 6)),8),((.full [13,3] (some 8)),8),((.full [13,3] (some 10)),9),((.full [13,3] (some 12)),9),((.full [13,3] (some 14)),9),((.full [13,3] (some 16)),9),((.full [13,3] (some 18)),9),((.full [13,4] none),10),((.full [13,4] (some 0)),11),((.full [13,4] (some 2)),11),((.full [13,4] (some 4)),11),((.full [13,4] (some 6)),12),((.full [13,4] (some 8)),12),((.full [13,4] (some 10)),0),((.full [13,4] (some 12)),0),((.full [13,4] (some 14)),0),((.full [13,4] (some 16)),0),((.full [13,4] (some 18)),0),((.full [13,5] none),13),((.full [13,5] (some 0)),1),((.full [13,5] (some 2)),1),((.full [13,5] (some 4)),1),((.full [13,5] (some 6)),1),((.full [13,5] (some 8)),1),((.full [13,5] (some 10)),3),((.full [13,5] (some 12)),3),((.full [13,5] (some 14)),3),((.full [13,5] (some 16)),3),((.full [13,5] (some 18)),3),((.full [13,6] none),14),((.full [13,6] (some 0)),4),((.full [13,6] (some 2)),4),((.full [13,6] (some 4)),4),((.full [13,6] (some 6)),4)]

private theorem prefix_check_2_46 :
    inputChunk_2_46.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_46.map Prod.fst = inputChunk_2_46 := by decide
  have hh := rows_cover inputRows_2_46 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_46, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_46

private def inputChunk_2_47 : List CausalView := [(.full [13,6] (some 8)),(.full [13,6] (some 10)),(.full [13,6] (some 12)),(.full [13,6] (some 14)),(.full [13,6] (some 16)),(.full [13,6] (some 18)),(.full [13,7] none),(.full [13,7] (some 0)),(.full [13,7] (some 2)),(.full [13,7] (some 4)),(.full [13,7] (some 6)),(.full [13,7] (some 8)),(.full [13,7] (some 10)),(.full [13,7] (some 12)),(.full [13,7] (some 14)),(.full [13,7] (some 16)),(.full [13,7] (some 18)),(.full [13,8] none),(.full [13,8] (some 0)),(.full [13,8] (some 2)),(.full [13,8] (some 4)),(.full [13,8] (some 6)),(.full [13,8] (some 8)),(.full [13,8] (some 10)),(.full [13,8] (some 12)),(.full [13,8] (some 14)),(.full [13,8] (some 16)),(.full [13,8] (some 18)),(.full [13,9] none),(.full [13,9] (some 0)),(.full [13,9] (some 2)),(.full [13,9] (some 4)),(.full [13,9] (some 6)),(.full [13,9] (some 8)),(.full [13,9] (some 10)),(.full [13,9] (some 12)),(.full [13,9] (some 14)),(.full [13,9] (some 16)),(.full [13,9] (some 18)),(.full [13,10] none),(.full [13,10] (some 0)),(.full [13,10] (some 2)),(.full [13,10] (some 4)),(.full [13,10] (some 6)),(.full [13,10] (some 8)),(.full [13,10] (some 10)),(.full [13,10] (some 12)),(.full [13,10] (some 14)),(.full [13,10] (some 16)),(.full [13,10] (some 18)),(.full [13,11] none),(.full [13,11] (some 0)),(.full [13,11] (some 2)),(.full [13,11] (some 4)),(.full [13,11] (some 6)),(.full [13,11] (some 8)),(.full [13,11] (some 10)),(.full [13,11] (some 12)),(.full [13,11] (some 14)),(.full [13,11] (some 16)),(.full [13,11] (some 18)),(.full [13,12] none),(.full [13,12] (some 0)),(.full [13,12] (some 2))]

private def inputRows_2_47 : List (CausalView × Nat) := [((.full [13,6] (some 8)),4),((.full [13,6] (some 10)),5),((.full [13,6] (some 12)),5),((.full [13,6] (some 14)),5),((.full [13,6] (some 16)),5),((.full [13,6] (some 18)),5),((.full [13,7] none),14),((.full [13,7] (some 0)),6),((.full [13,7] (some 2)),6),((.full [13,7] (some 4)),6),((.full [13,7] (some 6)),6),((.full [13,7] (some 8)),6),((.full [13,7] (some 10)),8),((.full [13,7] (some 12)),8),((.full [13,7] (some 14)),8),((.full [13,7] (some 16)),8),((.full [13,7] (some 18)),8),((.full [13,8] none),15),((.full [13,8] (some 0)),9),((.full [13,8] (some 2)),9),((.full [13,8] (some 4)),9),((.full [13,8] (some 6)),9),((.full [13,8] (some 8)),9),((.full [13,8] (some 10)),11),((.full [13,8] (some 12)),11),((.full [13,8] (some 14)),11),((.full [13,8] (some 16)),11),((.full [13,8] (some 18)),11),((.full [13,9] none),16),((.full [13,9] (some 0)),11),((.full [13,9] (some 2)),11),((.full [13,9] (some 4)),12),((.full [13,9] (some 6)),12),((.full [13,9] (some 8)),12),((.full [13,9] (some 10)),17),((.full [13,9] (some 12)),17),((.full [13,9] (some 14)),17),((.full [13,9] (some 16)),17),((.full [13,9] (some 18)),17),((.full [13,10] none),18),((.full [13,10] (some 0)),19),((.full [13,10] (some 2)),19),((.full [13,10] (some 4)),19),((.full [13,10] (some 6)),19),((.full [13,10] (some 8)),19),((.full [13,10] (some 10)),20),((.full [13,10] (some 12)),20),((.full [13,10] (some 14)),20),((.full [13,10] (some 16)),20),((.full [13,10] (some 18)),20),((.full [13,11] none),21),((.full [13,11] (some 0)),22),((.full [13,11] (some 2)),22),((.full [13,11] (some 4)),22),((.full [13,11] (some 6)),22),((.full [13,11] (some 8)),22),((.full [13,11] (some 10)),23),((.full [13,11] (some 12)),23),((.full [13,11] (some 14)),23),((.full [13,11] (some 16)),23),((.full [13,11] (some 18)),23),((.full [13,12] none),24),((.full [13,12] (some 0)),25),((.full [13,12] (some 2)),25)]

private theorem prefix_check_2_47 :
    inputChunk_2_47.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_47.map Prod.fst = inputChunk_2_47 := by decide
  have hh := rows_cover inputRows_2_47 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_47, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_47

private def inputChunk_2_48 : List CausalView := [(.full [13,12] (some 4)),(.full [13,12] (some 6)),(.full [13,12] (some 8)),(.full [13,12] (some 10)),(.full [13,12] (some 12)),(.full [13,12] (some 14)),(.full [13,12] (some 16)),(.full [13,12] (some 18)),(.full [13,13] none),(.full [13,13] (some 0)),(.full [13,13] (some 2)),(.full [13,13] (some 4)),(.full [13,13] (some 6)),(.full [13,13] (some 8)),(.full [13,13] (some 10)),(.full [13,13] (some 12)),(.full [13,13] (some 14)),(.full [13,13] (some 16)),(.full [13,13] (some 18)),(.full [13,14] none),(.full [13,14] (some 0)),(.full [13,14] (some 2)),(.full [13,14] (some 4)),(.full [13,14] (some 6)),(.full [13,14] (some 8)),(.full [13,14] (some 10)),(.full [13,14] (some 12)),(.full [13,14] (some 14)),(.full [13,14] (some 16)),(.full [13,14] (some 18)),(.full [13,15] none),(.full [13,15] (some 0)),(.full [13,15] (some 2)),(.full [13,15] (some 4)),(.full [13,15] (some 6)),(.full [13,15] (some 8)),(.full [13,15] (some 10)),(.full [13,15] (some 12)),(.full [13,15] (some 14)),(.full [13,15] (some 16)),(.full [13,15] (some 18)),(.full [13,16] none),(.full [13,16] (some 0)),(.full [13,16] (some 2)),(.full [13,16] (some 4)),(.full [13,16] (some 6)),(.full [13,16] (some 8)),(.full [13,16] (some 10)),(.full [13,16] (some 12)),(.full [13,16] (some 14)),(.full [13,16] (some 16)),(.full [13,16] (some 18)),(.full [13,17] none),(.full [13,17] (some 0)),(.full [13,17] (some 2)),(.full [13,17] (some 4)),(.full [13,17] (some 6)),(.full [13,17] (some 8)),(.full [13,17] (some 10)),(.full [13,17] (some 12)),(.full [13,17] (some 14)),(.full [13,17] (some 16)),(.full [13,17] (some 18)),(.full [13,18] none)]

private def inputRows_2_48 : List (CausalView × Nat) := [((.full [13,12] (some 4)),25),((.full [13,12] (some 6)),25),((.full [13,12] (some 8)),25),((.full [13,12] (some 10)),26),((.full [13,12] (some 12)),26),((.full [13,12] (some 14)),26),((.full [13,12] (some 16)),26),((.full [13,12] (some 18)),26),((.full [13,13] none),24),((.full [13,13] (some 0)),27),((.full [13,13] (some 2)),27),((.full [13,13] (some 4)),27),((.full [13,13] (some 6)),27),((.full [13,13] (some 8)),27),((.full [13,13] (some 10)),28),((.full [13,13] (some 12)),28),((.full [13,13] (some 14)),28),((.full [13,13] (some 16)),28),((.full [13,13] (some 18)),28),((.full [13,14] none),29),((.full [13,14] (some 0)),30),((.full [13,14] (some 2)),30),((.full [13,14] (some 4)),31),((.full [13,14] (some 6)),31),((.full [13,14] (some 8)),31),((.full [13,14] (some 10)),19),((.full [13,14] (some 12)),19),((.full [13,14] (some 14)),19),((.full [13,14] (some 16)),19),((.full [13,14] (some 18)),19),((.full [13,15] none),32),((.full [13,15] (some 0)),20),((.full [13,15] (some 2)),20),((.full [13,15] (some 4)),20),((.full [13,15] (some 6)),20),((.full [13,15] (some 8)),20),((.full [13,15] (some 10)),22),((.full [13,15] (some 12)),22),((.full [13,15] (some 14)),22),((.full [13,15] (some 16)),22),((.full [13,15] (some 18)),22),((.full [13,16] none),32),((.full [13,16] (some 0)),23),((.full [13,16] (some 2)),23),((.full [13,16] (some 4)),23),((.full [13,16] (some 6)),23),((.full [13,16] (some 8)),23),((.full [13,16] (some 10)),25),((.full [13,16] (some 12)),25),((.full [13,16] (some 14)),25),((.full [13,16] (some 16)),25),((.full [13,16] (some 18)),25),((.full [13,17] none),33),((.full [13,17] (some 0)),26),((.full [13,17] (some 2)),26),((.full [13,17] (some 4)),26),((.full [13,17] (some 6)),26),((.full [13,17] (some 8)),26),((.full [13,17] (some 10)),27),((.full [13,17] (some 12)),27),((.full [13,17] (some 14)),27),((.full [13,17] (some 16)),27),((.full [13,17] (some 18)),27),((.full [13,18] none),34)]

private theorem prefix_check_2_48 :
    inputChunk_2_48.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_48.map Prod.fst = inputChunk_2_48 := by decide
  have hh := rows_cover inputRows_2_48 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_48, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_48

private def inputChunk_2_49 : List CausalView := [(.full [13,18] (some 0)),(.full [13,18] (some 2)),(.full [13,18] (some 4)),(.full [13,18] (some 6)),(.full [13,18] (some 8)),(.full [13,18] (some 10)),(.full [13,18] (some 12)),(.full [13,18] (some 14)),(.full [13,18] (some 16)),(.full [13,18] (some 18)),(.full [14,0] none),(.full [14,0] (some 0)),(.full [14,0] (some 2)),(.full [14,0] (some 4)),(.full [14,0] (some 6)),(.full [14,0] (some 8)),(.full [14,0] (some 10)),(.full [14,0] (some 12)),(.full [14,0] (some 14)),(.full [14,0] (some 16)),(.full [14,0] (some 18)),(.full [14,1] none),(.full [14,1] (some 0)),(.full [14,1] (some 2)),(.full [14,1] (some 4)),(.full [14,1] (some 6)),(.full [14,1] (some 8)),(.full [14,1] (some 10)),(.full [14,1] (some 12)),(.full [14,1] (some 14)),(.full [14,1] (some 16)),(.full [14,1] (some 18)),(.full [14,2] none),(.full [14,2] (some 0)),(.full [14,2] (some 2)),(.full [14,2] (some 4)),(.full [14,2] (some 6)),(.full [14,2] (some 8)),(.full [14,2] (some 10)),(.full [14,2] (some 12)),(.full [14,2] (some 14)),(.full [14,2] (some 16)),(.full [14,2] (some 18)),(.full [14,3] none),(.full [14,3] (some 0)),(.full [14,3] (some 2)),(.full [14,3] (some 4)),(.full [14,3] (some 6)),(.full [14,3] (some 8)),(.full [14,3] (some 10)),(.full [14,3] (some 12)),(.full [14,3] (some 14)),(.full [14,3] (some 16)),(.full [14,3] (some 18)),(.full [14,4] none),(.full [14,4] (some 0)),(.full [14,4] (some 2)),(.full [14,4] (some 4)),(.full [14,4] (some 6)),(.full [14,4] (some 8)),(.full [14,4] (some 10)),(.full [14,4] (some 12)),(.full [14,4] (some 14)),(.full [14,4] (some 16))]

private def inputRows_2_49 : List (CausalView × Nat) := [((.full [13,18] (some 0)),28),((.full [13,18] (some 2)),28),((.full [13,18] (some 4)),28),((.full [13,18] (some 6)),28),((.full [13,18] (some 8)),28),((.full [13,18] (some 10)),30),((.full [13,18] (some 12)),30),((.full [13,18] (some 14)),30),((.full [13,18] (some 16)),30),((.full [13,18] (some 18)),30),((.full [14,0] none),35),((.full [14,0] (some 0)),36),((.full [14,0] (some 2)),36),((.full [14,0] (some 4)),36),((.full [14,0] (some 6)),36),((.full [14,0] (some 8)),36),((.full [14,0] (some 10)),37),((.full [14,0] (some 12)),37),((.full [14,0] (some 14)),37),((.full [14,0] (some 16)),37),((.full [14,0] (some 18)),37),((.full [14,1] none),35),((.full [14,1] (some 0)),38),((.full [14,1] (some 2)),38),((.full [14,1] (some 4)),38),((.full [14,1] (some 6)),38),((.full [14,1] (some 8)),38),((.full [14,1] (some 10)),39),((.full [14,1] (some 12)),39),((.full [14,1] (some 14)),39),((.full [14,1] (some 16)),39),((.full [14,1] (some 18)),39),((.full [14,2] none),40),((.full [14,2] (some 0)),41),((.full [14,2] (some 2)),41),((.full [14,2] (some 4)),41),((.full [14,2] (some 6)),41),((.full [14,2] (some 8)),41),((.full [14,2] (some 10)),42),((.full [14,2] (some 12)),42),((.full [14,2] (some 14)),42),((.full [14,2] (some 16)),42),((.full [14,2] (some 18)),42),((.full [14,3] none),0),((.full [14,3] (some 0)),43),((.full [14,3] (some 2)),43),((.full [14,3] (some 4)),43),((.full [14,3] (some 6)),43),((.full [14,3] (some 8)),43),((.full [14,3] (some 10)),0),((.full [14,3] (some 12)),0),((.full [14,3] (some 14)),0),((.full [14,3] (some 16)),0),((.full [14,3] (some 18)),0),((.full [14,4] none),0),((.full [14,4] (some 0)),0),((.full [14,4] (some 2)),0),((.full [14,4] (some 4)),0),((.full [14,4] (some 6)),0),((.full [14,4] (some 8)),0),((.full [14,4] (some 10)),0),((.full [14,4] (some 12)),0),((.full [14,4] (some 14)),0),((.full [14,4] (some 16)),0)]

private theorem prefix_check_2_49 :
    inputChunk_2_49.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_49.map Prod.fst = inputChunk_2_49 := by decide
  have hh := rows_cover inputRows_2_49 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_49, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_49

private def inputChunk_2_50 : List CausalView := [(.full [14,4] (some 18)),(.full [14,5] none),(.full [14,5] (some 0)),(.full [14,5] (some 2)),(.full [14,5] (some 4)),(.full [14,5] (some 6)),(.full [14,5] (some 8)),(.full [14,5] (some 10)),(.full [14,5] (some 12)),(.full [14,5] (some 14)),(.full [14,5] (some 16)),(.full [14,5] (some 18)),(.full [14,6] none),(.full [14,6] (some 0)),(.full [14,6] (some 2)),(.full [14,6] (some 4)),(.full [14,6] (some 6)),(.full [14,6] (some 8)),(.full [14,6] (some 10)),(.full [14,6] (some 12)),(.full [14,6] (some 14)),(.full [14,6] (some 16)),(.full [14,6] (some 18)),(.full [14,7] none),(.full [14,7] (some 0)),(.full [14,7] (some 2)),(.full [14,7] (some 4)),(.full [14,7] (some 6)),(.full [14,7] (some 8)),(.full [14,7] (some 10)),(.full [14,7] (some 12)),(.full [14,7] (some 14)),(.full [14,7] (some 16)),(.full [14,7] (some 18)),(.full [14,8] none),(.full [14,8] (some 0)),(.full [14,8] (some 2)),(.full [14,8] (some 4)),(.full [14,8] (some 6)),(.full [14,8] (some 8)),(.full [14,8] (some 10)),(.full [14,8] (some 12)),(.full [14,8] (some 14)),(.full [14,8] (some 16)),(.full [14,8] (some 18)),(.full [14,9] none),(.full [14,9] (some 0)),(.full [14,9] (some 2)),(.full [14,9] (some 4)),(.full [14,9] (some 6)),(.full [14,9] (some 8)),(.full [14,9] (some 10)),(.full [14,9] (some 12)),(.full [14,9] (some 14)),(.full [14,9] (some 16)),(.full [14,9] (some 18)),(.full [14,10] none),(.full [14,10] (some 0)),(.full [14,10] (some 2)),(.full [14,10] (some 4)),(.full [14,10] (some 6)),(.full [14,10] (some 8)),(.full [14,10] (some 10)),(.full [14,10] (some 12))]

private def inputRows_2_50 : List (CausalView × Nat) := [((.full [14,4] (some 18)),0),((.full [14,5] none),0),((.full [14,5] (some 0)),0),((.full [14,5] (some 2)),0),((.full [14,5] (some 4)),0),((.full [14,5] (some 6)),0),((.full [14,5] (some 8)),0),((.full [14,5] (some 10)),0),((.full [14,5] (some 12)),0),((.full [14,5] (some 14)),0),((.full [14,5] (some 16)),0),((.full [14,5] (some 18)),0),((.full [14,6] none),0),((.full [14,6] (some 0)),0),((.full [14,6] (some 2)),0),((.full [14,6] (some 4)),0),((.full [14,6] (some 6)),0),((.full [14,6] (some 8)),0),((.full [14,6] (some 10)),0),((.full [14,6] (some 12)),0),((.full [14,6] (some 14)),0),((.full [14,6] (some 16)),0),((.full [14,6] (some 18)),0),((.full [14,7] none),0),((.full [14,7] (some 0)),0),((.full [14,7] (some 2)),0),((.full [14,7] (some 4)),0),((.full [14,7] (some 6)),0),((.full [14,7] (some 8)),0),((.full [14,7] (some 10)),0),((.full [14,7] (some 12)),0),((.full [14,7] (some 14)),0),((.full [14,7] (some 16)),0),((.full [14,7] (some 18)),0),((.full [14,8] none),0),((.full [14,8] (some 0)),0),((.full [14,8] (some 2)),0),((.full [14,8] (some 4)),0),((.full [14,8] (some 6)),0),((.full [14,8] (some 8)),0),((.full [14,8] (some 10)),0),((.full [14,8] (some 12)),0),((.full [14,8] (some 14)),0),((.full [14,8] (some 16)),0),((.full [14,8] (some 18)),0),((.full [14,9] none),0),((.full [14,9] (some 0)),0),((.full [14,9] (some 2)),0),((.full [14,9] (some 4)),0),((.full [14,9] (some 6)),0),((.full [14,9] (some 8)),0),((.full [14,9] (some 10)),0),((.full [14,9] (some 12)),0),((.full [14,9] (some 14)),0),((.full [14,9] (some 16)),0),((.full [14,9] (some 18)),0),((.full [14,10] none),0),((.full [14,10] (some 0)),0),((.full [14,10] (some 2)),0),((.full [14,10] (some 4)),0),((.full [14,10] (some 6)),0),((.full [14,10] (some 8)),0),((.full [14,10] (some 10)),0),((.full [14,10] (some 12)),0)]

private theorem prefix_check_2_50 :
    inputChunk_2_50.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_50.map Prod.fst = inputChunk_2_50 := by decide
  have hh := rows_cover inputRows_2_50 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_50, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_50

private def inputChunk_2_51 : List CausalView := [(.full [14,10] (some 14)),(.full [14,10] (some 16)),(.full [14,10] (some 18)),(.full [14,11] none),(.full [14,11] (some 0)),(.full [14,11] (some 2)),(.full [14,11] (some 4)),(.full [14,11] (some 6)),(.full [14,11] (some 8)),(.full [14,11] (some 10)),(.full [14,11] (some 12)),(.full [14,11] (some 14)),(.full [14,11] (some 16)),(.full [14,11] (some 18)),(.full [14,12] none),(.full [14,12] (some 0)),(.full [14,12] (some 2)),(.full [14,12] (some 4)),(.full [14,12] (some 6)),(.full [14,12] (some 8)),(.full [14,12] (some 10)),(.full [14,12] (some 12)),(.full [14,12] (some 14)),(.full [14,12] (some 16)),(.full [14,12] (some 18)),(.full [14,13] none),(.full [14,13] (some 0)),(.full [14,13] (some 2)),(.full [14,13] (some 4)),(.full [14,13] (some 6)),(.full [14,13] (some 8)),(.full [14,13] (some 10)),(.full [14,13] (some 12)),(.full [14,13] (some 14)),(.full [14,13] (some 16)),(.full [14,13] (some 18)),(.full [14,14] none),(.full [14,14] (some 0)),(.full [14,14] (some 2)),(.full [14,14] (some 4)),(.full [14,14] (some 6)),(.full [14,14] (some 8)),(.full [14,14] (some 10)),(.full [14,14] (some 12)),(.full [14,14] (some 14)),(.full [14,14] (some 16)),(.full [14,14] (some 18)),(.full [14,15] none),(.full [14,15] (some 0)),(.full [14,15] (some 2)),(.full [14,15] (some 4)),(.full [14,15] (some 6)),(.full [14,15] (some 8)),(.full [14,15] (some 10)),(.full [14,15] (some 12)),(.full [14,15] (some 14)),(.full [14,15] (some 16)),(.full [14,15] (some 18)),(.full [14,16] none),(.full [14,16] (some 0)),(.full [14,16] (some 2)),(.full [14,16] (some 4)),(.full [14,16] (some 6)),(.full [14,16] (some 8))]

private def inputRows_2_51 : List (CausalView × Nat) := [((.full [14,10] (some 14)),0),((.full [14,10] (some 16)),0),((.full [14,10] (some 18)),0),((.full [14,11] none),0),((.full [14,11] (some 0)),0),((.full [14,11] (some 2)),0),((.full [14,11] (some 4)),0),((.full [14,11] (some 6)),0),((.full [14,11] (some 8)),0),((.full [14,11] (some 10)),0),((.full [14,11] (some 12)),0),((.full [14,11] (some 14)),0),((.full [14,11] (some 16)),0),((.full [14,11] (some 18)),0),((.full [14,12] none),0),((.full [14,12] (some 0)),0),((.full [14,12] (some 2)),0),((.full [14,12] (some 4)),0),((.full [14,12] (some 6)),0),((.full [14,12] (some 8)),0),((.full [14,12] (some 10)),0),((.full [14,12] (some 12)),0),((.full [14,12] (some 14)),0),((.full [14,12] (some 16)),0),((.full [14,12] (some 18)),0),((.full [14,13] none),0),((.full [14,13] (some 0)),0),((.full [14,13] (some 2)),0),((.full [14,13] (some 4)),0),((.full [14,13] (some 6)),0),((.full [14,13] (some 8)),0),((.full [14,13] (some 10)),0),((.full [14,13] (some 12)),0),((.full [14,13] (some 14)),0),((.full [14,13] (some 16)),0),((.full [14,13] (some 18)),0),((.full [14,14] none),0),((.full [14,14] (some 0)),0),((.full [14,14] (some 2)),0),((.full [14,14] (some 4)),0),((.full [14,14] (some 6)),0),((.full [14,14] (some 8)),0),((.full [14,14] (some 10)),0),((.full [14,14] (some 12)),0),((.full [14,14] (some 14)),0),((.full [14,14] (some 16)),0),((.full [14,14] (some 18)),0),((.full [14,15] none),0),((.full [14,15] (some 0)),0),((.full [14,15] (some 2)),0),((.full [14,15] (some 4)),0),((.full [14,15] (some 6)),0),((.full [14,15] (some 8)),0),((.full [14,15] (some 10)),0),((.full [14,15] (some 12)),0),((.full [14,15] (some 14)),0),((.full [14,15] (some 16)),0),((.full [14,15] (some 18)),0),((.full [14,16] none),0),((.full [14,16] (some 0)),0),((.full [14,16] (some 2)),0),((.full [14,16] (some 4)),0),((.full [14,16] (some 6)),0),((.full [14,16] (some 8)),0)]

private theorem prefix_check_2_51 :
    inputChunk_2_51.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_51.map Prod.fst = inputChunk_2_51 := by decide
  have hh := rows_cover inputRows_2_51 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_51, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_51

private def inputChunk_2_52 : List CausalView := [(.full [14,16] (some 10)),(.full [14,16] (some 12)),(.full [14,16] (some 14)),(.full [14,16] (some 16)),(.full [14,16] (some 18)),(.full [14,17] none),(.full [14,17] (some 0)),(.full [14,17] (some 2)),(.full [14,17] (some 4)),(.full [14,17] (some 6)),(.full [14,17] (some 8)),(.full [14,17] (some 10)),(.full [14,17] (some 12)),(.full [14,17] (some 14)),(.full [14,17] (some 16)),(.full [14,17] (some 18)),(.full [14,18] none),(.full [14,18] (some 0)),(.full [14,18] (some 2)),(.full [14,18] (some 4)),(.full [14,18] (some 6)),(.full [14,18] (some 8)),(.full [14,18] (some 10)),(.full [14,18] (some 12)),(.full [14,18] (some 14)),(.full [14,18] (some 16)),(.full [14,18] (some 18)),(.full [15,0] none),(.full [15,0] (some 0)),(.full [15,0] (some 2)),(.full [15,0] (some 4)),(.full [15,0] (some 6)),(.full [15,0] (some 8)),(.full [15,0] (some 10)),(.full [15,0] (some 12)),(.full [15,0] (some 14)),(.full [15,0] (some 16)),(.full [15,0] (some 18)),(.full [15,1] none),(.full [15,1] (some 0)),(.full [15,1] (some 2)),(.full [15,1] (some 4)),(.full [15,1] (some 6)),(.full [15,1] (some 8)),(.full [15,1] (some 10)),(.full [15,1] (some 12)),(.full [15,1] (some 14)),(.full [15,1] (some 16)),(.full [15,1] (some 18)),(.full [15,2] none),(.full [15,2] (some 0)),(.full [15,2] (some 2)),(.full [15,2] (some 4)),(.full [15,2] (some 6)),(.full [15,2] (some 8)),(.full [15,2] (some 10)),(.full [15,2] (some 12)),(.full [15,2] (some 14)),(.full [15,2] (some 16)),(.full [15,2] (some 18)),(.full [15,3] none),(.full [15,3] (some 0)),(.full [15,3] (some 2)),(.full [15,3] (some 4))]

private def inputRows_2_52 : List (CausalView × Nat) := [((.full [14,16] (some 10)),0),((.full [14,16] (some 12)),0),((.full [14,16] (some 14)),0),((.full [14,16] (some 16)),0),((.full [14,16] (some 18)),0),((.full [14,17] none),0),((.full [14,17] (some 0)),0),((.full [14,17] (some 2)),0),((.full [14,17] (some 4)),0),((.full [14,17] (some 6)),0),((.full [14,17] (some 8)),0),((.full [14,17] (some 10)),0),((.full [14,17] (some 12)),0),((.full [14,17] (some 14)),0),((.full [14,17] (some 16)),0),((.full [14,17] (some 18)),0),((.full [14,18] none),0),((.full [14,18] (some 0)),0),((.full [14,18] (some 2)),0),((.full [14,18] (some 4)),0),((.full [14,18] (some 6)),0),((.full [14,18] (some 8)),0),((.full [14,18] (some 10)),0),((.full [14,18] (some 12)),0),((.full [14,18] (some 14)),0),((.full [14,18] (some 16)),0),((.full [14,18] (some 18)),0),((.full [15,0] none),0),((.full [15,0] (some 0)),0),((.full [15,0] (some 2)),0),((.full [15,0] (some 4)),0),((.full [15,0] (some 6)),0),((.full [15,0] (some 8)),0),((.full [15,0] (some 10)),0),((.full [15,0] (some 12)),0),((.full [15,0] (some 14)),0),((.full [15,0] (some 16)),0),((.full [15,0] (some 18)),0),((.full [15,1] none),0),((.full [15,1] (some 0)),0),((.full [15,1] (some 2)),0),((.full [15,1] (some 4)),0),((.full [15,1] (some 6)),0),((.full [15,1] (some 8)),0),((.full [15,1] (some 10)),0),((.full [15,1] (some 12)),0),((.full [15,1] (some 14)),0),((.full [15,1] (some 16)),0),((.full [15,1] (some 18)),0),((.full [15,2] none),0),((.full [15,2] (some 0)),0),((.full [15,2] (some 2)),0),((.full [15,2] (some 4)),0),((.full [15,2] (some 6)),0),((.full [15,2] (some 8)),0),((.full [15,2] (some 10)),0),((.full [15,2] (some 12)),0),((.full [15,2] (some 14)),0),((.full [15,2] (some 16)),0),((.full [15,2] (some 18)),0),((.full [15,3] none),0),((.full [15,3] (some 0)),0),((.full [15,3] (some 2)),0),((.full [15,3] (some 4)),0)]

private theorem prefix_check_2_52 :
    inputChunk_2_52.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_52.map Prod.fst = inputChunk_2_52 := by decide
  have hh := rows_cover inputRows_2_52 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_52, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_52

private def inputChunk_2_53 : List CausalView := [(.full [15,3] (some 6)),(.full [15,3] (some 8)),(.full [15,3] (some 10)),(.full [15,3] (some 12)),(.full [15,3] (some 14)),(.full [15,3] (some 16)),(.full [15,3] (some 18)),(.full [15,4] none),(.full [15,4] (some 0)),(.full [15,4] (some 2)),(.full [15,4] (some 4)),(.full [15,4] (some 6)),(.full [15,4] (some 8)),(.full [15,4] (some 10)),(.full [15,4] (some 12)),(.full [15,4] (some 14)),(.full [15,4] (some 16)),(.full [15,4] (some 18)),(.full [15,5] none),(.full [15,5] (some 0)),(.full [15,5] (some 2)),(.full [15,5] (some 4)),(.full [15,5] (some 6)),(.full [15,5] (some 8)),(.full [15,5] (some 10)),(.full [15,5] (some 12)),(.full [15,5] (some 14)),(.full [15,5] (some 16)),(.full [15,5] (some 18)),(.full [15,6] none),(.full [15,6] (some 0)),(.full [15,6] (some 2)),(.full [15,6] (some 4)),(.full [15,6] (some 6)),(.full [15,6] (some 8)),(.full [15,6] (some 10)),(.full [15,6] (some 12)),(.full [15,6] (some 14)),(.full [15,6] (some 16)),(.full [15,6] (some 18)),(.full [15,7] none),(.full [15,7] (some 0)),(.full [15,7] (some 2)),(.full [15,7] (some 4)),(.full [15,7] (some 6)),(.full [15,7] (some 8)),(.full [15,7] (some 10)),(.full [15,7] (some 12)),(.full [15,7] (some 14)),(.full [15,7] (some 16)),(.full [15,7] (some 18)),(.full [15,8] none),(.full [15,8] (some 0)),(.full [15,8] (some 2)),(.full [15,8] (some 4)),(.full [15,8] (some 6)),(.full [15,8] (some 8)),(.full [15,8] (some 10)),(.full [15,8] (some 12)),(.full [15,8] (some 14)),(.full [15,8] (some 16)),(.full [15,8] (some 18)),(.full [15,9] none),(.full [15,9] (some 0))]

private def inputRows_2_53 : List (CausalView × Nat) := [((.full [15,3] (some 6)),0),((.full [15,3] (some 8)),0),((.full [15,3] (some 10)),0),((.full [15,3] (some 12)),0),((.full [15,3] (some 14)),0),((.full [15,3] (some 16)),0),((.full [15,3] (some 18)),0),((.full [15,4] none),0),((.full [15,4] (some 0)),0),((.full [15,4] (some 2)),0),((.full [15,4] (some 4)),0),((.full [15,4] (some 6)),0),((.full [15,4] (some 8)),0),((.full [15,4] (some 10)),0),((.full [15,4] (some 12)),0),((.full [15,4] (some 14)),0),((.full [15,4] (some 16)),0),((.full [15,4] (some 18)),0),((.full [15,5] none),0),((.full [15,5] (some 0)),0),((.full [15,5] (some 2)),0),((.full [15,5] (some 4)),0),((.full [15,5] (some 6)),0),((.full [15,5] (some 8)),0),((.full [15,5] (some 10)),0),((.full [15,5] (some 12)),0),((.full [15,5] (some 14)),0),((.full [15,5] (some 16)),0),((.full [15,5] (some 18)),0),((.full [15,6] none),0),((.full [15,6] (some 0)),0),((.full [15,6] (some 2)),0),((.full [15,6] (some 4)),0),((.full [15,6] (some 6)),0),((.full [15,6] (some 8)),0),((.full [15,6] (some 10)),0),((.full [15,6] (some 12)),0),((.full [15,6] (some 14)),0),((.full [15,6] (some 16)),0),((.full [15,6] (some 18)),0),((.full [15,7] none),0),((.full [15,7] (some 0)),0),((.full [15,7] (some 2)),0),((.full [15,7] (some 4)),0),((.full [15,7] (some 6)),0),((.full [15,7] (some 8)),0),((.full [15,7] (some 10)),0),((.full [15,7] (some 12)),0),((.full [15,7] (some 14)),0),((.full [15,7] (some 16)),0),((.full [15,7] (some 18)),0),((.full [15,8] none),0),((.full [15,8] (some 0)),0),((.full [15,8] (some 2)),0),((.full [15,8] (some 4)),0),((.full [15,8] (some 6)),0),((.full [15,8] (some 8)),0),((.full [15,8] (some 10)),0),((.full [15,8] (some 12)),0),((.full [15,8] (some 14)),0),((.full [15,8] (some 16)),0),((.full [15,8] (some 18)),0),((.full [15,9] none),0),((.full [15,9] (some 0)),0)]

private theorem prefix_check_2_53 :
    inputChunk_2_53.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_53.map Prod.fst = inputChunk_2_53 := by decide
  have hh := rows_cover inputRows_2_53 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_53, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_53

private def inputChunk_2_54 : List CausalView := [(.full [15,9] (some 2)),(.full [15,9] (some 4)),(.full [15,9] (some 6)),(.full [15,9] (some 8)),(.full [15,9] (some 10)),(.full [15,9] (some 12)),(.full [15,9] (some 14)),(.full [15,9] (some 16)),(.full [15,9] (some 18)),(.full [15,10] none),(.full [15,10] (some 0)),(.full [15,10] (some 2)),(.full [15,10] (some 4)),(.full [15,10] (some 6)),(.full [15,10] (some 8)),(.full [15,10] (some 10)),(.full [15,10] (some 12)),(.full [15,10] (some 14)),(.full [15,10] (some 16)),(.full [15,10] (some 18)),(.full [15,11] none),(.full [15,11] (some 0)),(.full [15,11] (some 2)),(.full [15,11] (some 4)),(.full [15,11] (some 6)),(.full [15,11] (some 8)),(.full [15,11] (some 10)),(.full [15,11] (some 12)),(.full [15,11] (some 14)),(.full [15,11] (some 16)),(.full [15,11] (some 18)),(.full [15,12] none),(.full [15,12] (some 0)),(.full [15,12] (some 2)),(.full [15,12] (some 4)),(.full [15,12] (some 6)),(.full [15,12] (some 8)),(.full [15,12] (some 10)),(.full [15,12] (some 12)),(.full [15,12] (some 14)),(.full [15,12] (some 16)),(.full [15,12] (some 18)),(.full [15,13] none),(.full [15,13] (some 0)),(.full [15,13] (some 2)),(.full [15,13] (some 4)),(.full [15,13] (some 6)),(.full [15,13] (some 8)),(.full [15,13] (some 10)),(.full [15,13] (some 12)),(.full [15,13] (some 14)),(.full [15,13] (some 16)),(.full [15,13] (some 18)),(.full [15,14] none),(.full [15,14] (some 0)),(.full [15,14] (some 2)),(.full [15,14] (some 4)),(.full [15,14] (some 6)),(.full [15,14] (some 8)),(.full [15,14] (some 10)),(.full [15,14] (some 12)),(.full [15,14] (some 14)),(.full [15,14] (some 16)),(.full [15,14] (some 18))]

private def inputRows_2_54 : List (CausalView × Nat) := [((.full [15,9] (some 2)),0),((.full [15,9] (some 4)),0),((.full [15,9] (some 6)),0),((.full [15,9] (some 8)),0),((.full [15,9] (some 10)),0),((.full [15,9] (some 12)),0),((.full [15,9] (some 14)),0),((.full [15,9] (some 16)),0),((.full [15,9] (some 18)),0),((.full [15,10] none),0),((.full [15,10] (some 0)),0),((.full [15,10] (some 2)),0),((.full [15,10] (some 4)),0),((.full [15,10] (some 6)),0),((.full [15,10] (some 8)),0),((.full [15,10] (some 10)),0),((.full [15,10] (some 12)),0),((.full [15,10] (some 14)),0),((.full [15,10] (some 16)),0),((.full [15,10] (some 18)),0),((.full [15,11] none),0),((.full [15,11] (some 0)),0),((.full [15,11] (some 2)),0),((.full [15,11] (some 4)),0),((.full [15,11] (some 6)),0),((.full [15,11] (some 8)),0),((.full [15,11] (some 10)),0),((.full [15,11] (some 12)),0),((.full [15,11] (some 14)),0),((.full [15,11] (some 16)),0),((.full [15,11] (some 18)),0),((.full [15,12] none),0),((.full [15,12] (some 0)),0),((.full [15,12] (some 2)),0),((.full [15,12] (some 4)),0),((.full [15,12] (some 6)),0),((.full [15,12] (some 8)),0),((.full [15,12] (some 10)),0),((.full [15,12] (some 12)),0),((.full [15,12] (some 14)),0),((.full [15,12] (some 16)),0),((.full [15,12] (some 18)),0),((.full [15,13] none),0),((.full [15,13] (some 0)),0),((.full [15,13] (some 2)),0),((.full [15,13] (some 4)),0),((.full [15,13] (some 6)),0),((.full [15,13] (some 8)),0),((.full [15,13] (some 10)),0),((.full [15,13] (some 12)),0),((.full [15,13] (some 14)),0),((.full [15,13] (some 16)),0),((.full [15,13] (some 18)),0),((.full [15,14] none),0),((.full [15,14] (some 0)),0),((.full [15,14] (some 2)),0),((.full [15,14] (some 4)),0),((.full [15,14] (some 6)),0),((.full [15,14] (some 8)),0),((.full [15,14] (some 10)),0),((.full [15,14] (some 12)),0),((.full [15,14] (some 14)),0),((.full [15,14] (some 16)),0),((.full [15,14] (some 18)),0)]

private theorem prefix_check_2_54 :
    inputChunk_2_54.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_54.map Prod.fst = inputChunk_2_54 := by decide
  have hh := rows_cover inputRows_2_54 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_54, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_54

private def inputChunk_2_55 : List CausalView := [(.full [15,15] none),(.full [15,15] (some 0)),(.full [15,15] (some 2)),(.full [15,15] (some 4)),(.full [15,15] (some 6)),(.full [15,15] (some 8)),(.full [15,15] (some 10)),(.full [15,15] (some 12)),(.full [15,15] (some 14)),(.full [15,15] (some 16)),(.full [15,15] (some 18)),(.full [15,16] none),(.full [15,16] (some 0)),(.full [15,16] (some 2)),(.full [15,16] (some 4)),(.full [15,16] (some 6)),(.full [15,16] (some 8)),(.full [15,16] (some 10)),(.full [15,16] (some 12)),(.full [15,16] (some 14)),(.full [15,16] (some 16)),(.full [15,16] (some 18)),(.full [15,17] none),(.full [15,17] (some 0)),(.full [15,17] (some 2)),(.full [15,17] (some 4)),(.full [15,17] (some 6)),(.full [15,17] (some 8)),(.full [15,17] (some 10)),(.full [15,17] (some 12)),(.full [15,17] (some 14)),(.full [15,17] (some 16)),(.full [15,17] (some 18)),(.full [15,18] none),(.full [15,18] (some 0)),(.full [15,18] (some 2)),(.full [15,18] (some 4)),(.full [15,18] (some 6)),(.full [15,18] (some 8)),(.full [15,18] (some 10)),(.full [15,18] (some 12)),(.full [15,18] (some 14)),(.full [15,18] (some 16)),(.full [15,18] (some 18)),(.full [16,0] none),(.full [16,0] (some 0)),(.full [16,0] (some 2)),(.full [16,0] (some 4)),(.full [16,0] (some 6)),(.full [16,0] (some 8)),(.full [16,0] (some 10)),(.full [16,0] (some 12)),(.full [16,0] (some 14)),(.full [16,0] (some 16)),(.full [16,0] (some 18)),(.full [16,1] none),(.full [16,1] (some 0)),(.full [16,1] (some 2)),(.full [16,1] (some 4)),(.full [16,1] (some 6)),(.full [16,1] (some 8)),(.full [16,1] (some 10)),(.full [16,1] (some 12)),(.full [16,1] (some 14))]

private def inputRows_2_55 : List (CausalView × Nat) := [((.full [15,15] none),0),((.full [15,15] (some 0)),0),((.full [15,15] (some 2)),0),((.full [15,15] (some 4)),0),((.full [15,15] (some 6)),0),((.full [15,15] (some 8)),0),((.full [15,15] (some 10)),0),((.full [15,15] (some 12)),0),((.full [15,15] (some 14)),0),((.full [15,15] (some 16)),0),((.full [15,15] (some 18)),0),((.full [15,16] none),0),((.full [15,16] (some 0)),0),((.full [15,16] (some 2)),0),((.full [15,16] (some 4)),0),((.full [15,16] (some 6)),0),((.full [15,16] (some 8)),0),((.full [15,16] (some 10)),0),((.full [15,16] (some 12)),0),((.full [15,16] (some 14)),0),((.full [15,16] (some 16)),0),((.full [15,16] (some 18)),0),((.full [15,17] none),0),((.full [15,17] (some 0)),0),((.full [15,17] (some 2)),0),((.full [15,17] (some 4)),0),((.full [15,17] (some 6)),0),((.full [15,17] (some 8)),0),((.full [15,17] (some 10)),0),((.full [15,17] (some 12)),0),((.full [15,17] (some 14)),0),((.full [15,17] (some 16)),0),((.full [15,17] (some 18)),0),((.full [15,18] none),0),((.full [15,18] (some 0)),0),((.full [15,18] (some 2)),0),((.full [15,18] (some 4)),0),((.full [15,18] (some 6)),0),((.full [15,18] (some 8)),0),((.full [15,18] (some 10)),0),((.full [15,18] (some 12)),0),((.full [15,18] (some 14)),0),((.full [15,18] (some 16)),0),((.full [15,18] (some 18)),0),((.full [16,0] none),0),((.full [16,0] (some 0)),0),((.full [16,0] (some 2)),0),((.full [16,0] (some 4)),0),((.full [16,0] (some 6)),0),((.full [16,0] (some 8)),0),((.full [16,0] (some 10)),0),((.full [16,0] (some 12)),0),((.full [16,0] (some 14)),0),((.full [16,0] (some 16)),0),((.full [16,0] (some 18)),0),((.full [16,1] none),0),((.full [16,1] (some 0)),0),((.full [16,1] (some 2)),0),((.full [16,1] (some 4)),0),((.full [16,1] (some 6)),0),((.full [16,1] (some 8)),0),((.full [16,1] (some 10)),0),((.full [16,1] (some 12)),0),((.full [16,1] (some 14)),0)]

private theorem prefix_check_2_55 :
    inputChunk_2_55.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_55.map Prod.fst = inputChunk_2_55 := by decide
  have hh := rows_cover inputRows_2_55 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_55, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_55

private def inputChunk_2_56 : List CausalView := [(.full [16,1] (some 16)),(.full [16,1] (some 18)),(.full [16,2] none),(.full [16,2] (some 0)),(.full [16,2] (some 2)),(.full [16,2] (some 4)),(.full [16,2] (some 6)),(.full [16,2] (some 8)),(.full [16,2] (some 10)),(.full [16,2] (some 12)),(.full [16,2] (some 14)),(.full [16,2] (some 16)),(.full [16,2] (some 18)),(.full [16,3] none),(.full [16,3] (some 0)),(.full [16,3] (some 2)),(.full [16,3] (some 4)),(.full [16,3] (some 6)),(.full [16,3] (some 8)),(.full [16,3] (some 10)),(.full [16,3] (some 12)),(.full [16,3] (some 14)),(.full [16,3] (some 16)),(.full [16,3] (some 18)),(.full [16,4] none),(.full [16,4] (some 0)),(.full [16,4] (some 2)),(.full [16,4] (some 4)),(.full [16,4] (some 6)),(.full [16,4] (some 8)),(.full [16,4] (some 10)),(.full [16,4] (some 12)),(.full [16,4] (some 14)),(.full [16,4] (some 16)),(.full [16,4] (some 18)),(.full [16,5] none),(.full [16,5] (some 0)),(.full [16,5] (some 2)),(.full [16,5] (some 4)),(.full [16,5] (some 6)),(.full [16,5] (some 8)),(.full [16,5] (some 10)),(.full [16,5] (some 12)),(.full [16,5] (some 14)),(.full [16,5] (some 16)),(.full [16,5] (some 18)),(.full [16,6] none),(.full [16,6] (some 0)),(.full [16,6] (some 2)),(.full [16,6] (some 4)),(.full [16,6] (some 6)),(.full [16,6] (some 8)),(.full [16,6] (some 10)),(.full [16,6] (some 12)),(.full [16,6] (some 14)),(.full [16,6] (some 16)),(.full [16,6] (some 18)),(.full [16,7] none),(.full [16,7] (some 0)),(.full [16,7] (some 2)),(.full [16,7] (some 4)),(.full [16,7] (some 6)),(.full [16,7] (some 8)),(.full [16,7] (some 10))]

private def inputRows_2_56 : List (CausalView × Nat) := [((.full [16,1] (some 16)),0),((.full [16,1] (some 18)),0),((.full [16,2] none),0),((.full [16,2] (some 0)),0),((.full [16,2] (some 2)),0),((.full [16,2] (some 4)),0),((.full [16,2] (some 6)),0),((.full [16,2] (some 8)),0),((.full [16,2] (some 10)),0),((.full [16,2] (some 12)),0),((.full [16,2] (some 14)),0),((.full [16,2] (some 16)),0),((.full [16,2] (some 18)),0),((.full [16,3] none),0),((.full [16,3] (some 0)),0),((.full [16,3] (some 2)),0),((.full [16,3] (some 4)),0),((.full [16,3] (some 6)),0),((.full [16,3] (some 8)),0),((.full [16,3] (some 10)),0),((.full [16,3] (some 12)),0),((.full [16,3] (some 14)),0),((.full [16,3] (some 16)),0),((.full [16,3] (some 18)),0),((.full [16,4] none),0),((.full [16,4] (some 0)),0),((.full [16,4] (some 2)),0),((.full [16,4] (some 4)),0),((.full [16,4] (some 6)),0),((.full [16,4] (some 8)),0),((.full [16,4] (some 10)),0),((.full [16,4] (some 12)),0),((.full [16,4] (some 14)),0),((.full [16,4] (some 16)),0),((.full [16,4] (some 18)),0),((.full [16,5] none),0),((.full [16,5] (some 0)),0),((.full [16,5] (some 2)),0),((.full [16,5] (some 4)),0),((.full [16,5] (some 6)),0),((.full [16,5] (some 8)),0),((.full [16,5] (some 10)),0),((.full [16,5] (some 12)),0),((.full [16,5] (some 14)),0),((.full [16,5] (some 16)),0),((.full [16,5] (some 18)),0),((.full [16,6] none),0),((.full [16,6] (some 0)),0),((.full [16,6] (some 2)),0),((.full [16,6] (some 4)),0),((.full [16,6] (some 6)),0),((.full [16,6] (some 8)),0),((.full [16,6] (some 10)),0),((.full [16,6] (some 12)),0),((.full [16,6] (some 14)),0),((.full [16,6] (some 16)),0),((.full [16,6] (some 18)),0),((.full [16,7] none),0),((.full [16,7] (some 0)),0),((.full [16,7] (some 2)),0),((.full [16,7] (some 4)),0),((.full [16,7] (some 6)),0),((.full [16,7] (some 8)),0),((.full [16,7] (some 10)),0)]

private theorem prefix_check_2_56 :
    inputChunk_2_56.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_56.map Prod.fst = inputChunk_2_56 := by decide
  have hh := rows_cover inputRows_2_56 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_56, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_56

private def inputChunk_2_57 : List CausalView := [(.full [16,7] (some 12)),(.full [16,7] (some 14)),(.full [16,7] (some 16)),(.full [16,7] (some 18)),(.full [16,8] none),(.full [16,8] (some 0)),(.full [16,8] (some 2)),(.full [16,8] (some 4)),(.full [16,8] (some 6)),(.full [16,8] (some 8)),(.full [16,8] (some 10)),(.full [16,8] (some 12)),(.full [16,8] (some 14)),(.full [16,8] (some 16)),(.full [16,8] (some 18)),(.full [16,9] none),(.full [16,9] (some 0)),(.full [16,9] (some 2)),(.full [16,9] (some 4)),(.full [16,9] (some 6)),(.full [16,9] (some 8)),(.full [16,9] (some 10)),(.full [16,9] (some 12)),(.full [16,9] (some 14)),(.full [16,9] (some 16)),(.full [16,9] (some 18)),(.full [16,10] none),(.full [16,10] (some 0)),(.full [16,10] (some 2)),(.full [16,10] (some 4)),(.full [16,10] (some 6)),(.full [16,10] (some 8)),(.full [16,10] (some 10)),(.full [16,10] (some 12)),(.full [16,10] (some 14)),(.full [16,10] (some 16)),(.full [16,10] (some 18)),(.full [16,11] none),(.full [16,11] (some 0)),(.full [16,11] (some 2)),(.full [16,11] (some 4)),(.full [16,11] (some 6)),(.full [16,11] (some 8)),(.full [16,11] (some 10)),(.full [16,11] (some 12)),(.full [16,11] (some 14)),(.full [16,11] (some 16)),(.full [16,11] (some 18)),(.full [16,12] none),(.full [16,12] (some 0)),(.full [16,12] (some 2)),(.full [16,12] (some 4)),(.full [16,12] (some 6)),(.full [16,12] (some 8)),(.full [16,12] (some 10)),(.full [16,12] (some 12)),(.full [16,12] (some 14)),(.full [16,12] (some 16)),(.full [16,12] (some 18)),(.full [16,13] none),(.full [16,13] (some 0)),(.full [16,13] (some 2)),(.full [16,13] (some 4)),(.full [16,13] (some 6))]

private def inputRows_2_57 : List (CausalView × Nat) := [((.full [16,7] (some 12)),0),((.full [16,7] (some 14)),0),((.full [16,7] (some 16)),0),((.full [16,7] (some 18)),0),((.full [16,8] none),0),((.full [16,8] (some 0)),0),((.full [16,8] (some 2)),0),((.full [16,8] (some 4)),0),((.full [16,8] (some 6)),0),((.full [16,8] (some 8)),0),((.full [16,8] (some 10)),0),((.full [16,8] (some 12)),0),((.full [16,8] (some 14)),0),((.full [16,8] (some 16)),0),((.full [16,8] (some 18)),0),((.full [16,9] none),0),((.full [16,9] (some 0)),0),((.full [16,9] (some 2)),0),((.full [16,9] (some 4)),0),((.full [16,9] (some 6)),0),((.full [16,9] (some 8)),0),((.full [16,9] (some 10)),0),((.full [16,9] (some 12)),0),((.full [16,9] (some 14)),0),((.full [16,9] (some 16)),0),((.full [16,9] (some 18)),0),((.full [16,10] none),0),((.full [16,10] (some 0)),0),((.full [16,10] (some 2)),0),((.full [16,10] (some 4)),0),((.full [16,10] (some 6)),0),((.full [16,10] (some 8)),0),((.full [16,10] (some 10)),0),((.full [16,10] (some 12)),0),((.full [16,10] (some 14)),0),((.full [16,10] (some 16)),0),((.full [16,10] (some 18)),0),((.full [16,11] none),0),((.full [16,11] (some 0)),0),((.full [16,11] (some 2)),0),((.full [16,11] (some 4)),0),((.full [16,11] (some 6)),0),((.full [16,11] (some 8)),0),((.full [16,11] (some 10)),0),((.full [16,11] (some 12)),0),((.full [16,11] (some 14)),0),((.full [16,11] (some 16)),0),((.full [16,11] (some 18)),0),((.full [16,12] none),0),((.full [16,12] (some 0)),0),((.full [16,12] (some 2)),0),((.full [16,12] (some 4)),0),((.full [16,12] (some 6)),0),((.full [16,12] (some 8)),0),((.full [16,12] (some 10)),0),((.full [16,12] (some 12)),0),((.full [16,12] (some 14)),0),((.full [16,12] (some 16)),0),((.full [16,12] (some 18)),0),((.full [16,13] none),0),((.full [16,13] (some 0)),0),((.full [16,13] (some 2)),0),((.full [16,13] (some 4)),0),((.full [16,13] (some 6)),0)]

private theorem prefix_check_2_57 :
    inputChunk_2_57.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_57.map Prod.fst = inputChunk_2_57 := by decide
  have hh := rows_cover inputRows_2_57 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_57, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_57

private def inputChunk_2_58 : List CausalView := [(.full [16,13] (some 8)),(.full [16,13] (some 10)),(.full [16,13] (some 12)),(.full [16,13] (some 14)),(.full [16,13] (some 16)),(.full [16,13] (some 18)),(.full [16,14] none),(.full [16,14] (some 0)),(.full [16,14] (some 2)),(.full [16,14] (some 4)),(.full [16,14] (some 6)),(.full [16,14] (some 8)),(.full [16,14] (some 10)),(.full [16,14] (some 12)),(.full [16,14] (some 14)),(.full [16,14] (some 16)),(.full [16,14] (some 18)),(.full [16,15] none),(.full [16,15] (some 0)),(.full [16,15] (some 2)),(.full [16,15] (some 4)),(.full [16,15] (some 6)),(.full [16,15] (some 8)),(.full [16,15] (some 10)),(.full [16,15] (some 12)),(.full [16,15] (some 14)),(.full [16,15] (some 16)),(.full [16,15] (some 18)),(.full [16,16] none),(.full [16,16] (some 0)),(.full [16,16] (some 2)),(.full [16,16] (some 4)),(.full [16,16] (some 6)),(.full [16,16] (some 8)),(.full [16,16] (some 10)),(.full [16,16] (some 12)),(.full [16,16] (some 14)),(.full [16,16] (some 16)),(.full [16,16] (some 18)),(.full [16,17] none),(.full [16,17] (some 0)),(.full [16,17] (some 2)),(.full [16,17] (some 4)),(.full [16,17] (some 6)),(.full [16,17] (some 8)),(.full [16,17] (some 10)),(.full [16,17] (some 12)),(.full [16,17] (some 14)),(.full [16,17] (some 16)),(.full [16,17] (some 18)),(.full [16,18] none),(.full [16,18] (some 0)),(.full [16,18] (some 2)),(.full [16,18] (some 4)),(.full [16,18] (some 6)),(.full [16,18] (some 8)),(.full [16,18] (some 10)),(.full [16,18] (some 12)),(.full [16,18] (some 14)),(.full [16,18] (some 16)),(.full [16,18] (some 18)),(.full [17,0] none),(.full [17,0] (some 0)),(.full [17,0] (some 2))]

private def inputRows_2_58 : List (CausalView × Nat) := [((.full [16,13] (some 8)),0),((.full [16,13] (some 10)),0),((.full [16,13] (some 12)),0),((.full [16,13] (some 14)),0),((.full [16,13] (some 16)),0),((.full [16,13] (some 18)),0),((.full [16,14] none),0),((.full [16,14] (some 0)),0),((.full [16,14] (some 2)),0),((.full [16,14] (some 4)),0),((.full [16,14] (some 6)),0),((.full [16,14] (some 8)),0),((.full [16,14] (some 10)),0),((.full [16,14] (some 12)),0),((.full [16,14] (some 14)),0),((.full [16,14] (some 16)),0),((.full [16,14] (some 18)),0),((.full [16,15] none),0),((.full [16,15] (some 0)),0),((.full [16,15] (some 2)),0),((.full [16,15] (some 4)),0),((.full [16,15] (some 6)),0),((.full [16,15] (some 8)),0),((.full [16,15] (some 10)),0),((.full [16,15] (some 12)),0),((.full [16,15] (some 14)),0),((.full [16,15] (some 16)),0),((.full [16,15] (some 18)),0),((.full [16,16] none),0),((.full [16,16] (some 0)),0),((.full [16,16] (some 2)),0),((.full [16,16] (some 4)),0),((.full [16,16] (some 6)),0),((.full [16,16] (some 8)),0),((.full [16,16] (some 10)),0),((.full [16,16] (some 12)),0),((.full [16,16] (some 14)),0),((.full [16,16] (some 16)),0),((.full [16,16] (some 18)),0),((.full [16,17] none),0),((.full [16,17] (some 0)),0),((.full [16,17] (some 2)),0),((.full [16,17] (some 4)),0),((.full [16,17] (some 6)),0),((.full [16,17] (some 8)),0),((.full [16,17] (some 10)),0),((.full [16,17] (some 12)),0),((.full [16,17] (some 14)),0),((.full [16,17] (some 16)),0),((.full [16,17] (some 18)),0),((.full [16,18] none),0),((.full [16,18] (some 0)),0),((.full [16,18] (some 2)),0),((.full [16,18] (some 4)),0),((.full [16,18] (some 6)),0),((.full [16,18] (some 8)),0),((.full [16,18] (some 10)),0),((.full [16,18] (some 12)),0),((.full [16,18] (some 14)),0),((.full [16,18] (some 16)),0),((.full [16,18] (some 18)),0),((.full [17,0] none),0),((.full [17,0] (some 0)),0),((.full [17,0] (some 2)),0)]

private theorem prefix_check_2_58 :
    inputChunk_2_58.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_58.map Prod.fst = inputChunk_2_58 := by decide
  have hh := rows_cover inputRows_2_58 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_58, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_58

private def inputChunk_2_59 : List CausalView := [(.full [17,0] (some 4)),(.full [17,0] (some 6)),(.full [17,0] (some 8)),(.full [17,0] (some 10)),(.full [17,0] (some 12)),(.full [17,0] (some 14)),(.full [17,0] (some 16)),(.full [17,0] (some 18)),(.full [17,1] none),(.full [17,1] (some 0)),(.full [17,1] (some 2)),(.full [17,1] (some 4)),(.full [17,1] (some 6)),(.full [17,1] (some 8)),(.full [17,1] (some 10)),(.full [17,1] (some 12)),(.full [17,1] (some 14)),(.full [17,1] (some 16)),(.full [17,1] (some 18)),(.full [17,2] none),(.full [17,2] (some 0)),(.full [17,2] (some 2)),(.full [17,2] (some 4)),(.full [17,2] (some 6)),(.full [17,2] (some 8)),(.full [17,2] (some 10)),(.full [17,2] (some 12)),(.full [17,2] (some 14)),(.full [17,2] (some 16)),(.full [17,2] (some 18)),(.full [17,3] none),(.full [17,3] (some 0)),(.full [17,3] (some 2)),(.full [17,3] (some 4)),(.full [17,3] (some 6)),(.full [17,3] (some 8)),(.full [17,3] (some 10)),(.full [17,3] (some 12)),(.full [17,3] (some 14)),(.full [17,3] (some 16)),(.full [17,3] (some 18)),(.full [17,4] none),(.full [17,4] (some 0)),(.full [17,4] (some 2)),(.full [17,4] (some 4)),(.full [17,4] (some 6)),(.full [17,4] (some 8)),(.full [17,4] (some 10)),(.full [17,4] (some 12)),(.full [17,4] (some 14)),(.full [17,4] (some 16)),(.full [17,4] (some 18)),(.full [17,5] none),(.full [17,5] (some 0)),(.full [17,5] (some 2)),(.full [17,5] (some 4)),(.full [17,5] (some 6)),(.full [17,5] (some 8)),(.full [17,5] (some 10)),(.full [17,5] (some 12)),(.full [17,5] (some 14)),(.full [17,5] (some 16)),(.full [17,5] (some 18)),(.full [17,6] none)]

private def inputRows_2_59 : List (CausalView × Nat) := [((.full [17,0] (some 4)),0),((.full [17,0] (some 6)),0),((.full [17,0] (some 8)),0),((.full [17,0] (some 10)),0),((.full [17,0] (some 12)),0),((.full [17,0] (some 14)),0),((.full [17,0] (some 16)),0),((.full [17,0] (some 18)),0),((.full [17,1] none),0),((.full [17,1] (some 0)),0),((.full [17,1] (some 2)),0),((.full [17,1] (some 4)),0),((.full [17,1] (some 6)),0),((.full [17,1] (some 8)),0),((.full [17,1] (some 10)),0),((.full [17,1] (some 12)),0),((.full [17,1] (some 14)),0),((.full [17,1] (some 16)),0),((.full [17,1] (some 18)),0),((.full [17,2] none),0),((.full [17,2] (some 0)),0),((.full [17,2] (some 2)),0),((.full [17,2] (some 4)),0),((.full [17,2] (some 6)),0),((.full [17,2] (some 8)),0),((.full [17,2] (some 10)),0),((.full [17,2] (some 12)),0),((.full [17,2] (some 14)),0),((.full [17,2] (some 16)),0),((.full [17,2] (some 18)),0),((.full [17,3] none),0),((.full [17,3] (some 0)),0),((.full [17,3] (some 2)),0),((.full [17,3] (some 4)),0),((.full [17,3] (some 6)),0),((.full [17,3] (some 8)),0),((.full [17,3] (some 10)),0),((.full [17,3] (some 12)),0),((.full [17,3] (some 14)),0),((.full [17,3] (some 16)),0),((.full [17,3] (some 18)),0),((.full [17,4] none),0),((.full [17,4] (some 0)),0),((.full [17,4] (some 2)),0),((.full [17,4] (some 4)),0),((.full [17,4] (some 6)),0),((.full [17,4] (some 8)),0),((.full [17,4] (some 10)),0),((.full [17,4] (some 12)),0),((.full [17,4] (some 14)),0),((.full [17,4] (some 16)),0),((.full [17,4] (some 18)),0),((.full [17,5] none),0),((.full [17,5] (some 0)),0),((.full [17,5] (some 2)),0),((.full [17,5] (some 4)),0),((.full [17,5] (some 6)),0),((.full [17,5] (some 8)),0),((.full [17,5] (some 10)),0),((.full [17,5] (some 12)),0),((.full [17,5] (some 14)),0),((.full [17,5] (some 16)),0),((.full [17,5] (some 18)),0),((.full [17,6] none),0)]

private theorem prefix_check_2_59 :
    inputChunk_2_59.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_59.map Prod.fst = inputChunk_2_59 := by decide
  have hh := rows_cover inputRows_2_59 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_59, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_59

private def inputChunk_2_60 : List CausalView := [(.full [17,6] (some 0)),(.full [17,6] (some 2)),(.full [17,6] (some 4)),(.full [17,6] (some 6)),(.full [17,6] (some 8)),(.full [17,6] (some 10)),(.full [17,6] (some 12)),(.full [17,6] (some 14)),(.full [17,6] (some 16)),(.full [17,6] (some 18)),(.full [17,7] none),(.full [17,7] (some 0)),(.full [17,7] (some 2)),(.full [17,7] (some 4)),(.full [17,7] (some 6)),(.full [17,7] (some 8)),(.full [17,7] (some 10)),(.full [17,7] (some 12)),(.full [17,7] (some 14)),(.full [17,7] (some 16)),(.full [17,7] (some 18)),(.full [17,8] none),(.full [17,8] (some 0)),(.full [17,8] (some 2)),(.full [17,8] (some 4)),(.full [17,8] (some 6)),(.full [17,8] (some 8)),(.full [17,8] (some 10)),(.full [17,8] (some 12)),(.full [17,8] (some 14)),(.full [17,8] (some 16)),(.full [17,8] (some 18)),(.full [17,9] none),(.full [17,9] (some 0)),(.full [17,9] (some 2)),(.full [17,9] (some 4)),(.full [17,9] (some 6)),(.full [17,9] (some 8)),(.full [17,9] (some 10)),(.full [17,9] (some 12)),(.full [17,9] (some 14)),(.full [17,9] (some 16)),(.full [17,9] (some 18)),(.full [17,10] none),(.full [17,10] (some 0)),(.full [17,10] (some 2)),(.full [17,10] (some 4)),(.full [17,10] (some 6)),(.full [17,10] (some 8)),(.full [17,10] (some 10)),(.full [17,10] (some 12)),(.full [17,10] (some 14)),(.full [17,10] (some 16)),(.full [17,10] (some 18)),(.full [17,11] none),(.full [17,11] (some 0)),(.full [17,11] (some 2)),(.full [17,11] (some 4)),(.full [17,11] (some 6)),(.full [17,11] (some 8)),(.full [17,11] (some 10)),(.full [17,11] (some 12)),(.full [17,11] (some 14)),(.full [17,11] (some 16))]

private def inputRows_2_60 : List (CausalView × Nat) := [((.full [17,6] (some 0)),0),((.full [17,6] (some 2)),0),((.full [17,6] (some 4)),0),((.full [17,6] (some 6)),0),((.full [17,6] (some 8)),0),((.full [17,6] (some 10)),0),((.full [17,6] (some 12)),0),((.full [17,6] (some 14)),0),((.full [17,6] (some 16)),0),((.full [17,6] (some 18)),0),((.full [17,7] none),0),((.full [17,7] (some 0)),0),((.full [17,7] (some 2)),0),((.full [17,7] (some 4)),0),((.full [17,7] (some 6)),0),((.full [17,7] (some 8)),0),((.full [17,7] (some 10)),0),((.full [17,7] (some 12)),0),((.full [17,7] (some 14)),0),((.full [17,7] (some 16)),0),((.full [17,7] (some 18)),0),((.full [17,8] none),0),((.full [17,8] (some 0)),0),((.full [17,8] (some 2)),0),((.full [17,8] (some 4)),0),((.full [17,8] (some 6)),0),((.full [17,8] (some 8)),0),((.full [17,8] (some 10)),0),((.full [17,8] (some 12)),0),((.full [17,8] (some 14)),0),((.full [17,8] (some 16)),0),((.full [17,8] (some 18)),0),((.full [17,9] none),0),((.full [17,9] (some 0)),0),((.full [17,9] (some 2)),0),((.full [17,9] (some 4)),0),((.full [17,9] (some 6)),0),((.full [17,9] (some 8)),0),((.full [17,9] (some 10)),0),((.full [17,9] (some 12)),0),((.full [17,9] (some 14)),0),((.full [17,9] (some 16)),0),((.full [17,9] (some 18)),0),((.full [17,10] none),0),((.full [17,10] (some 0)),0),((.full [17,10] (some 2)),0),((.full [17,10] (some 4)),0),((.full [17,10] (some 6)),0),((.full [17,10] (some 8)),0),((.full [17,10] (some 10)),0),((.full [17,10] (some 12)),0),((.full [17,10] (some 14)),0),((.full [17,10] (some 16)),0),((.full [17,10] (some 18)),0),((.full [17,11] none),0),((.full [17,11] (some 0)),0),((.full [17,11] (some 2)),0),((.full [17,11] (some 4)),0),((.full [17,11] (some 6)),0),((.full [17,11] (some 8)),0),((.full [17,11] (some 10)),0),((.full [17,11] (some 12)),0),((.full [17,11] (some 14)),0),((.full [17,11] (some 16)),0)]

private theorem prefix_check_2_60 :
    inputChunk_2_60.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_60.map Prod.fst = inputChunk_2_60 := by decide
  have hh := rows_cover inputRows_2_60 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_60, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_60

private def inputChunk_2_61 : List CausalView := [(.full [17,11] (some 18)),(.full [17,12] none),(.full [17,12] (some 0)),(.full [17,12] (some 2)),(.full [17,12] (some 4)),(.full [17,12] (some 6)),(.full [17,12] (some 8)),(.full [17,12] (some 10)),(.full [17,12] (some 12)),(.full [17,12] (some 14)),(.full [17,12] (some 16)),(.full [17,12] (some 18)),(.full [17,13] none),(.full [17,13] (some 0)),(.full [17,13] (some 2)),(.full [17,13] (some 4)),(.full [17,13] (some 6)),(.full [17,13] (some 8)),(.full [17,13] (some 10)),(.full [17,13] (some 12)),(.full [17,13] (some 14)),(.full [17,13] (some 16)),(.full [17,13] (some 18)),(.full [17,14] none),(.full [17,14] (some 0)),(.full [17,14] (some 2)),(.full [17,14] (some 4)),(.full [17,14] (some 6)),(.full [17,14] (some 8)),(.full [17,14] (some 10)),(.full [17,14] (some 12)),(.full [17,14] (some 14)),(.full [17,14] (some 16)),(.full [17,14] (some 18)),(.full [17,15] none),(.full [17,15] (some 0)),(.full [17,15] (some 2)),(.full [17,15] (some 4)),(.full [17,15] (some 6)),(.full [17,15] (some 8)),(.full [17,15] (some 10)),(.full [17,15] (some 12)),(.full [17,15] (some 14)),(.full [17,15] (some 16)),(.full [17,15] (some 18)),(.full [17,16] none),(.full [17,16] (some 0)),(.full [17,16] (some 2)),(.full [17,16] (some 4)),(.full [17,16] (some 6)),(.full [17,16] (some 8)),(.full [17,16] (some 10)),(.full [17,16] (some 12)),(.full [17,16] (some 14)),(.full [17,16] (some 16)),(.full [17,16] (some 18)),(.full [17,17] none),(.full [17,17] (some 0)),(.full [17,17] (some 2)),(.full [17,17] (some 4)),(.full [17,17] (some 6)),(.full [17,17] (some 8)),(.full [17,17] (some 10)),(.full [17,17] (some 12))]

private def inputRows_2_61 : List (CausalView × Nat) := [((.full [17,11] (some 18)),0),((.full [17,12] none),0),((.full [17,12] (some 0)),0),((.full [17,12] (some 2)),0),((.full [17,12] (some 4)),0),((.full [17,12] (some 6)),0),((.full [17,12] (some 8)),0),((.full [17,12] (some 10)),0),((.full [17,12] (some 12)),0),((.full [17,12] (some 14)),0),((.full [17,12] (some 16)),0),((.full [17,12] (some 18)),0),((.full [17,13] none),0),((.full [17,13] (some 0)),0),((.full [17,13] (some 2)),0),((.full [17,13] (some 4)),0),((.full [17,13] (some 6)),0),((.full [17,13] (some 8)),0),((.full [17,13] (some 10)),0),((.full [17,13] (some 12)),0),((.full [17,13] (some 14)),0),((.full [17,13] (some 16)),0),((.full [17,13] (some 18)),0),((.full [17,14] none),0),((.full [17,14] (some 0)),0),((.full [17,14] (some 2)),0),((.full [17,14] (some 4)),0),((.full [17,14] (some 6)),0),((.full [17,14] (some 8)),0),((.full [17,14] (some 10)),0),((.full [17,14] (some 12)),0),((.full [17,14] (some 14)),0),((.full [17,14] (some 16)),0),((.full [17,14] (some 18)),0),((.full [17,15] none),0),((.full [17,15] (some 0)),0),((.full [17,15] (some 2)),0),((.full [17,15] (some 4)),0),((.full [17,15] (some 6)),0),((.full [17,15] (some 8)),0),((.full [17,15] (some 10)),0),((.full [17,15] (some 12)),0),((.full [17,15] (some 14)),0),((.full [17,15] (some 16)),0),((.full [17,15] (some 18)),0),((.full [17,16] none),0),((.full [17,16] (some 0)),0),((.full [17,16] (some 2)),0),((.full [17,16] (some 4)),0),((.full [17,16] (some 6)),0),((.full [17,16] (some 8)),0),((.full [17,16] (some 10)),0),((.full [17,16] (some 12)),0),((.full [17,16] (some 14)),0),((.full [17,16] (some 16)),0),((.full [17,16] (some 18)),0),((.full [17,17] none),0),((.full [17,17] (some 0)),0),((.full [17,17] (some 2)),0),((.full [17,17] (some 4)),0),((.full [17,17] (some 6)),0),((.full [17,17] (some 8)),0),((.full [17,17] (some 10)),0),((.full [17,17] (some 12)),0)]

private theorem prefix_check_2_61 :
    inputChunk_2_61.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_61.map Prod.fst = inputChunk_2_61 := by decide
  have hh := rows_cover inputRows_2_61 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_61, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_61

private def inputChunk_2_62 : List CausalView := [(.full [17,17] (some 14)),(.full [17,17] (some 16)),(.full [17,17] (some 18)),(.full [17,18] none),(.full [17,18] (some 0)),(.full [17,18] (some 2)),(.full [17,18] (some 4)),(.full [17,18] (some 6)),(.full [17,18] (some 8)),(.full [17,18] (some 10)),(.full [17,18] (some 12)),(.full [17,18] (some 14)),(.full [17,18] (some 16)),(.full [17,18] (some 18)),(.full [18,0] none),(.full [18,0] (some 0)),(.full [18,0] (some 2)),(.full [18,0] (some 4)),(.full [18,0] (some 6)),(.full [18,0] (some 8)),(.full [18,0] (some 10)),(.full [18,0] (some 12)),(.full [18,0] (some 14)),(.full [18,0] (some 16)),(.full [18,0] (some 18)),(.full [18,1] none),(.full [18,1] (some 0)),(.full [18,1] (some 2)),(.full [18,1] (some 4)),(.full [18,1] (some 6)),(.full [18,1] (some 8)),(.full [18,1] (some 10)),(.full [18,1] (some 12)),(.full [18,1] (some 14)),(.full [18,1] (some 16)),(.full [18,1] (some 18)),(.full [18,2] none),(.full [18,2] (some 0)),(.full [18,2] (some 2)),(.full [18,2] (some 4)),(.full [18,2] (some 6)),(.full [18,2] (some 8)),(.full [18,2] (some 10)),(.full [18,2] (some 12)),(.full [18,2] (some 14)),(.full [18,2] (some 16)),(.full [18,2] (some 18)),(.full [18,3] none),(.full [18,3] (some 0)),(.full [18,3] (some 2)),(.full [18,3] (some 4)),(.full [18,3] (some 6)),(.full [18,3] (some 8)),(.full [18,3] (some 10)),(.full [18,3] (some 12)),(.full [18,3] (some 14)),(.full [18,3] (some 16)),(.full [18,3] (some 18)),(.full [18,4] none),(.full [18,4] (some 0)),(.full [18,4] (some 2)),(.full [18,4] (some 4)),(.full [18,4] (some 6)),(.full [18,4] (some 8))]

private def inputRows_2_62 : List (CausalView × Nat) := [((.full [17,17] (some 14)),0),((.full [17,17] (some 16)),0),((.full [17,17] (some 18)),0),((.full [17,18] none),0),((.full [17,18] (some 0)),0),((.full [17,18] (some 2)),0),((.full [17,18] (some 4)),0),((.full [17,18] (some 6)),0),((.full [17,18] (some 8)),0),((.full [17,18] (some 10)),0),((.full [17,18] (some 12)),0),((.full [17,18] (some 14)),0),((.full [17,18] (some 16)),0),((.full [17,18] (some 18)),0),((.full [18,0] none),0),((.full [18,0] (some 0)),0),((.full [18,0] (some 2)),0),((.full [18,0] (some 4)),0),((.full [18,0] (some 6)),0),((.full [18,0] (some 8)),0),((.full [18,0] (some 10)),0),((.full [18,0] (some 12)),0),((.full [18,0] (some 14)),0),((.full [18,0] (some 16)),0),((.full [18,0] (some 18)),0),((.full [18,1] none),0),((.full [18,1] (some 0)),0),((.full [18,1] (some 2)),0),((.full [18,1] (some 4)),0),((.full [18,1] (some 6)),0),((.full [18,1] (some 8)),0),((.full [18,1] (some 10)),0),((.full [18,1] (some 12)),0),((.full [18,1] (some 14)),0),((.full [18,1] (some 16)),0),((.full [18,1] (some 18)),0),((.full [18,2] none),0),((.full [18,2] (some 0)),0),((.full [18,2] (some 2)),0),((.full [18,2] (some 4)),0),((.full [18,2] (some 6)),0),((.full [18,2] (some 8)),0),((.full [18,2] (some 10)),0),((.full [18,2] (some 12)),0),((.full [18,2] (some 14)),0),((.full [18,2] (some 16)),0),((.full [18,2] (some 18)),0),((.full [18,3] none),0),((.full [18,3] (some 0)),0),((.full [18,3] (some 2)),0),((.full [18,3] (some 4)),0),((.full [18,3] (some 6)),0),((.full [18,3] (some 8)),0),((.full [18,3] (some 10)),0),((.full [18,3] (some 12)),0),((.full [18,3] (some 14)),0),((.full [18,3] (some 16)),0),((.full [18,3] (some 18)),0),((.full [18,4] none),0),((.full [18,4] (some 0)),0),((.full [18,4] (some 2)),0),((.full [18,4] (some 4)),0),((.full [18,4] (some 6)),0),((.full [18,4] (some 8)),0)]

private theorem prefix_check_2_62 :
    inputChunk_2_62.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_62.map Prod.fst = inputChunk_2_62 := by decide
  have hh := rows_cover inputRows_2_62 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_62, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_62

private def inputChunk_2_63 : List CausalView := [(.full [18,4] (some 10)),(.full [18,4] (some 12)),(.full [18,4] (some 14)),(.full [18,4] (some 16)),(.full [18,4] (some 18)),(.full [18,5] none),(.full [18,5] (some 0)),(.full [18,5] (some 2)),(.full [18,5] (some 4)),(.full [18,5] (some 6)),(.full [18,5] (some 8)),(.full [18,5] (some 10)),(.full [18,5] (some 12)),(.full [18,5] (some 14)),(.full [18,5] (some 16)),(.full [18,5] (some 18)),(.full [18,6] none),(.full [18,6] (some 0)),(.full [18,6] (some 2)),(.full [18,6] (some 4)),(.full [18,6] (some 6)),(.full [18,6] (some 8)),(.full [18,6] (some 10)),(.full [18,6] (some 12)),(.full [18,6] (some 14)),(.full [18,6] (some 16)),(.full [18,6] (some 18)),(.full [18,7] none),(.full [18,7] (some 0)),(.full [18,7] (some 2)),(.full [18,7] (some 4)),(.full [18,7] (some 6)),(.full [18,7] (some 8)),(.full [18,7] (some 10)),(.full [18,7] (some 12)),(.full [18,7] (some 14)),(.full [18,7] (some 16)),(.full [18,7] (some 18)),(.full [18,8] none),(.full [18,8] (some 0)),(.full [18,8] (some 2)),(.full [18,8] (some 4)),(.full [18,8] (some 6)),(.full [18,8] (some 8)),(.full [18,8] (some 10)),(.full [18,8] (some 12)),(.full [18,8] (some 14)),(.full [18,8] (some 16)),(.full [18,8] (some 18)),(.full [18,9] none),(.full [18,9] (some 0)),(.full [18,9] (some 2)),(.full [18,9] (some 4)),(.full [18,9] (some 6)),(.full [18,9] (some 8)),(.full [18,9] (some 10)),(.full [18,9] (some 12)),(.full [18,9] (some 14)),(.full [18,9] (some 16)),(.full [18,9] (some 18)),(.full [18,10] none),(.full [18,10] (some 0)),(.full [18,10] (some 2)),(.full [18,10] (some 4))]

private def inputRows_2_63 : List (CausalView × Nat) := [((.full [18,4] (some 10)),0),((.full [18,4] (some 12)),0),((.full [18,4] (some 14)),0),((.full [18,4] (some 16)),0),((.full [18,4] (some 18)),0),((.full [18,5] none),0),((.full [18,5] (some 0)),0),((.full [18,5] (some 2)),0),((.full [18,5] (some 4)),0),((.full [18,5] (some 6)),0),((.full [18,5] (some 8)),0),((.full [18,5] (some 10)),0),((.full [18,5] (some 12)),0),((.full [18,5] (some 14)),0),((.full [18,5] (some 16)),0),((.full [18,5] (some 18)),0),((.full [18,6] none),0),((.full [18,6] (some 0)),0),((.full [18,6] (some 2)),0),((.full [18,6] (some 4)),0),((.full [18,6] (some 6)),0),((.full [18,6] (some 8)),0),((.full [18,6] (some 10)),0),((.full [18,6] (some 12)),0),((.full [18,6] (some 14)),0),((.full [18,6] (some 16)),0),((.full [18,6] (some 18)),0),((.full [18,7] none),0),((.full [18,7] (some 0)),0),((.full [18,7] (some 2)),0),((.full [18,7] (some 4)),0),((.full [18,7] (some 6)),0),((.full [18,7] (some 8)),0),((.full [18,7] (some 10)),0),((.full [18,7] (some 12)),0),((.full [18,7] (some 14)),0),((.full [18,7] (some 16)),0),((.full [18,7] (some 18)),0),((.full [18,8] none),0),((.full [18,8] (some 0)),0),((.full [18,8] (some 2)),0),((.full [18,8] (some 4)),0),((.full [18,8] (some 6)),0),((.full [18,8] (some 8)),0),((.full [18,8] (some 10)),0),((.full [18,8] (some 12)),0),((.full [18,8] (some 14)),0),((.full [18,8] (some 16)),0),((.full [18,8] (some 18)),0),((.full [18,9] none),0),((.full [18,9] (some 0)),0),((.full [18,9] (some 2)),0),((.full [18,9] (some 4)),0),((.full [18,9] (some 6)),0),((.full [18,9] (some 8)),0),((.full [18,9] (some 10)),0),((.full [18,9] (some 12)),0),((.full [18,9] (some 14)),0),((.full [18,9] (some 16)),0),((.full [18,9] (some 18)),0),((.full [18,10] none),0),((.full [18,10] (some 0)),0),((.full [18,10] (some 2)),0),((.full [18,10] (some 4)),0)]

private theorem prefix_check_2_63 :
    inputChunk_2_63.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_63.map Prod.fst = inputChunk_2_63 := by decide
  have hh := rows_cover inputRows_2_63 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_63, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_63

private def inputChunk_2_64 : List CausalView := [(.full [18,10] (some 6)),(.full [18,10] (some 8)),(.full [18,10] (some 10)),(.full [18,10] (some 12)),(.full [18,10] (some 14)),(.full [18,10] (some 16)),(.full [18,10] (some 18)),(.full [18,11] none),(.full [18,11] (some 0)),(.full [18,11] (some 2)),(.full [18,11] (some 4)),(.full [18,11] (some 6)),(.full [18,11] (some 8)),(.full [18,11] (some 10)),(.full [18,11] (some 12)),(.full [18,11] (some 14)),(.full [18,11] (some 16)),(.full [18,11] (some 18)),(.full [18,12] none),(.full [18,12] (some 0)),(.full [18,12] (some 2)),(.full [18,12] (some 4)),(.full [18,12] (some 6)),(.full [18,12] (some 8)),(.full [18,12] (some 10)),(.full [18,12] (some 12)),(.full [18,12] (some 14)),(.full [18,12] (some 16)),(.full [18,12] (some 18)),(.full [18,13] none),(.full [18,13] (some 0)),(.full [18,13] (some 2)),(.full [18,13] (some 4)),(.full [18,13] (some 6)),(.full [18,13] (some 8)),(.full [18,13] (some 10)),(.full [18,13] (some 12)),(.full [18,13] (some 14)),(.full [18,13] (some 16)),(.full [18,13] (some 18)),(.full [18,14] none),(.full [18,14] (some 0)),(.full [18,14] (some 2)),(.full [18,14] (some 4)),(.full [18,14] (some 6)),(.full [18,14] (some 8)),(.full [18,14] (some 10)),(.full [18,14] (some 12)),(.full [18,14] (some 14)),(.full [18,14] (some 16)),(.full [18,14] (some 18)),(.full [18,15] none),(.full [18,15] (some 0)),(.full [18,15] (some 2)),(.full [18,15] (some 4)),(.full [18,15] (some 6)),(.full [18,15] (some 8)),(.full [18,15] (some 10)),(.full [18,15] (some 12)),(.full [18,15] (some 14)),(.full [18,15] (some 16)),(.full [18,15] (some 18)),(.full [18,16] none),(.full [18,16] (some 0))]

private def inputRows_2_64 : List (CausalView × Nat) := [((.full [18,10] (some 6)),0),((.full [18,10] (some 8)),0),((.full [18,10] (some 10)),0),((.full [18,10] (some 12)),0),((.full [18,10] (some 14)),0),((.full [18,10] (some 16)),0),((.full [18,10] (some 18)),0),((.full [18,11] none),0),((.full [18,11] (some 0)),0),((.full [18,11] (some 2)),0),((.full [18,11] (some 4)),0),((.full [18,11] (some 6)),0),((.full [18,11] (some 8)),0),((.full [18,11] (some 10)),0),((.full [18,11] (some 12)),0),((.full [18,11] (some 14)),0),((.full [18,11] (some 16)),0),((.full [18,11] (some 18)),0),((.full [18,12] none),0),((.full [18,12] (some 0)),0),((.full [18,12] (some 2)),0),((.full [18,12] (some 4)),0),((.full [18,12] (some 6)),0),((.full [18,12] (some 8)),0),((.full [18,12] (some 10)),0),((.full [18,12] (some 12)),0),((.full [18,12] (some 14)),0),((.full [18,12] (some 16)),0),((.full [18,12] (some 18)),0),((.full [18,13] none),0),((.full [18,13] (some 0)),0),((.full [18,13] (some 2)),0),((.full [18,13] (some 4)),0),((.full [18,13] (some 6)),0),((.full [18,13] (some 8)),0),((.full [18,13] (some 10)),0),((.full [18,13] (some 12)),0),((.full [18,13] (some 14)),0),((.full [18,13] (some 16)),0),((.full [18,13] (some 18)),0),((.full [18,14] none),0),((.full [18,14] (some 0)),0),((.full [18,14] (some 2)),0),((.full [18,14] (some 4)),0),((.full [18,14] (some 6)),0),((.full [18,14] (some 8)),0),((.full [18,14] (some 10)),0),((.full [18,14] (some 12)),0),((.full [18,14] (some 14)),0),((.full [18,14] (some 16)),0),((.full [18,14] (some 18)),0),((.full [18,15] none),0),((.full [18,15] (some 0)),0),((.full [18,15] (some 2)),0),((.full [18,15] (some 4)),0),((.full [18,15] (some 6)),0),((.full [18,15] (some 8)),0),((.full [18,15] (some 10)),0),((.full [18,15] (some 12)),0),((.full [18,15] (some 14)),0),((.full [18,15] (some 16)),0),((.full [18,15] (some 18)),0),((.full [18,16] none),0),((.full [18,16] (some 0)),0)]

private theorem prefix_check_2_64 :
    inputChunk_2_64.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_64.map Prod.fst = inputChunk_2_64 := by decide
  have hh := rows_cover inputRows_2_64 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_64, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_64

private def inputChunk_2_65 : List CausalView := [(.full [18,16] (some 2)),(.full [18,16] (some 4)),(.full [18,16] (some 6)),(.full [18,16] (some 8)),(.full [18,16] (some 10)),(.full [18,16] (some 12)),(.full [18,16] (some 14)),(.full [18,16] (some 16)),(.full [18,16] (some 18)),(.full [18,17] none),(.full [18,17] (some 0)),(.full [18,17] (some 2)),(.full [18,17] (some 4)),(.full [18,17] (some 6)),(.full [18,17] (some 8)),(.full [18,17] (some 10)),(.full [18,17] (some 12)),(.full [18,17] (some 14)),(.full [18,17] (some 16)),(.full [18,17] (some 18)),(.full [18,18] none),(.full [18,18] (some 0)),(.full [18,18] (some 2)),(.full [18,18] (some 4)),(.full [18,18] (some 6)),(.full [18,18] (some 8)),(.full [18,18] (some 10)),(.full [18,18] (some 12)),(.full [18,18] (some 14)),(.full [18,18] (some 16)),(.full [18,18] (some 18)),(.truncated [0,0]),(.truncated [0,1]),(.truncated [0,2]),(.truncated [0,3]),(.truncated [0,4]),(.truncated [0,5]),(.truncated [0,6]),(.truncated [0,7]),(.truncated [0,8]),(.truncated [0,9]),(.truncated [0,10]),(.truncated [0,11]),(.truncated [0,12]),(.truncated [0,13]),(.truncated [0,14]),(.truncated [0,15]),(.truncated [0,16]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13])]

private def inputRows_2_65 : List (CausalView × Nat) := [((.full [18,16] (some 2)),0),((.full [18,16] (some 4)),0),((.full [18,16] (some 6)),0),((.full [18,16] (some 8)),0),((.full [18,16] (some 10)),0),((.full [18,16] (some 12)),0),((.full [18,16] (some 14)),0),((.full [18,16] (some 16)),0),((.full [18,16] (some 18)),0),((.full [18,17] none),0),((.full [18,17] (some 0)),0),((.full [18,17] (some 2)),0),((.full [18,17] (some 4)),0),((.full [18,17] (some 6)),0),((.full [18,17] (some 8)),0),((.full [18,17] (some 10)),0),((.full [18,17] (some 12)),0),((.full [18,17] (some 14)),0),((.full [18,17] (some 16)),0),((.full [18,17] (some 18)),0),((.full [18,18] none),0),((.full [18,18] (some 0)),0),((.full [18,18] (some 2)),0),((.full [18,18] (some 4)),0),((.full [18,18] (some 6)),0),((.full [18,18] (some 8)),0),((.full [18,18] (some 10)),0),((.full [18,18] (some 12)),0),((.full [18,18] (some 14)),0),((.full [18,18] (some 16)),0),((.full [18,18] (some 18)),0),((.truncated [0,0]),0),((.truncated [0,1]),0),((.truncated [0,2]),0),((.truncated [0,3]),0),((.truncated [0,4]),0),((.truncated [0,5]),0),((.truncated [0,6]),0),((.truncated [0,7]),0),((.truncated [0,8]),0),((.truncated [0,9]),0),((.truncated [0,10]),0),((.truncated [0,11]),0),((.truncated [0,12]),0),((.truncated [0,13]),0),((.truncated [0,14]),0),((.truncated [0,15]),0),((.truncated [0,16]),0),((.truncated [0,17]),0),((.truncated [0,18]),0),((.truncated [1,0]),0),((.truncated [1,1]),0),((.truncated [1,2]),0),((.truncated [1,3]),0),((.truncated [1,4]),0),((.truncated [1,5]),0),((.truncated [1,6]),0),((.truncated [1,7]),0),((.truncated [1,8]),0),((.truncated [1,9]),0),((.truncated [1,10]),0),((.truncated [1,11]),0),((.truncated [1,12]),0),((.truncated [1,13]),0)]

private theorem prefix_check_2_65 :
    inputChunk_2_65.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_65.map Prod.fst = inputChunk_2_65 := by decide
  have hh := rows_cover inputRows_2_65 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_65, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_65

private def inputChunk_2_66 : List CausalView := [(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [3,18]),(.truncated [4,0]),(.truncated [4,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,0]),(.truncated [5,1])]

private def inputRows_2_66 : List (CausalView × Nat) := [((.truncated [1,14]),0),((.truncated [1,15]),0),((.truncated [1,16]),0),((.truncated [1,17]),0),((.truncated [1,18]),0),((.truncated [2,0]),0),((.truncated [2,1]),0),((.truncated [2,2]),0),((.truncated [2,3]),0),((.truncated [2,4]),0),((.truncated [2,5]),0),((.truncated [2,6]),0),((.truncated [2,7]),0),((.truncated [2,8]),0),((.truncated [2,9]),0),((.truncated [2,10]),0),((.truncated [2,11]),0),((.truncated [2,12]),0),((.truncated [2,13]),0),((.truncated [2,14]),0),((.truncated [2,15]),0),((.truncated [2,16]),0),((.truncated [2,17]),0),((.truncated [2,18]),0),((.truncated [3,0]),0),((.truncated [3,1]),0),((.truncated [3,2]),0),((.truncated [3,3]),0),((.truncated [3,4]),0),((.truncated [3,5]),0),((.truncated [3,6]),0),((.truncated [3,7]),0),((.truncated [3,8]),0),((.truncated [3,9]),0),((.truncated [3,10]),0),((.truncated [3,11]),0),((.truncated [3,12]),0),((.truncated [3,13]),0),((.truncated [3,14]),0),((.truncated [3,15]),0),((.truncated [3,16]),0),((.truncated [3,17]),0),((.truncated [3,18]),0),((.truncated [4,0]),0),((.truncated [4,1]),0),((.truncated [4,2]),0),((.truncated [4,3]),0),((.truncated [4,4]),0),((.truncated [4,5]),0),((.truncated [4,6]),0),((.truncated [4,7]),0),((.truncated [4,8]),0),((.truncated [4,9]),0),((.truncated [4,10]),0),((.truncated [4,11]),0),((.truncated [4,12]),0),((.truncated [4,13]),0),((.truncated [4,14]),0),((.truncated [4,15]),0),((.truncated [4,16]),0),((.truncated [4,17]),0),((.truncated [4,18]),0),((.truncated [5,0]),0),((.truncated [5,1]),0)]

private theorem prefix_check_2_66 :
    inputChunk_2_66.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_66.map Prod.fst = inputChunk_2_66 := by decide
  have hh := rows_cover inputRows_2_66 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_66, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_66

private def inputChunk_2_67 : List CausalView := [(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8])]

private def inputRows_2_67 : List (CausalView × Nat) := [((.truncated [5,2]),0),((.truncated [5,3]),0),((.truncated [5,4]),0),((.truncated [5,5]),0),((.truncated [5,6]),0),((.truncated [5,7]),0),((.truncated [5,8]),0),((.truncated [5,9]),0),((.truncated [5,10]),0),((.truncated [5,11]),0),((.truncated [5,12]),0),((.truncated [5,13]),0),((.truncated [5,14]),0),((.truncated [5,15]),0),((.truncated [5,16]),0),((.truncated [5,17]),0),((.truncated [5,18]),0),((.truncated [6,0]),0),((.truncated [6,1]),0),((.truncated [6,2]),0),((.truncated [6,3]),0),((.truncated [6,4]),0),((.truncated [6,5]),0),((.truncated [6,6]),0),((.truncated [6,7]),0),((.truncated [6,8]),0),((.truncated [6,9]),0),((.truncated [6,10]),0),((.truncated [6,11]),0),((.truncated [6,12]),0),((.truncated [6,13]),0),((.truncated [6,14]),0),((.truncated [6,15]),0),((.truncated [6,16]),0),((.truncated [6,17]),0),((.truncated [6,18]),0),((.truncated [7,0]),0),((.truncated [7,1]),0),((.truncated [7,2]),0),((.truncated [7,3]),0),((.truncated [7,4]),0),((.truncated [7,5]),0),((.truncated [7,6]),0),((.truncated [7,7]),0),((.truncated [7,8]),0),((.truncated [7,9]),0),((.truncated [7,10]),0),((.truncated [7,11]),0),((.truncated [7,12]),0),((.truncated [7,13]),0),((.truncated [7,14]),0),((.truncated [7,15]),0),((.truncated [7,16]),0),((.truncated [7,17]),0),((.truncated [7,18]),0),((.truncated [8,0]),0),((.truncated [8,1]),0),((.truncated [8,2]),0),((.truncated [8,3]),0),((.truncated [8,4]),0),((.truncated [8,5]),0),((.truncated [8,6]),0),((.truncated [8,7]),0),((.truncated [8,8]),0)]

private theorem prefix_check_2_67 :
    inputChunk_2_67.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_67.map Prod.fst = inputChunk_2_67 := by decide
  have hh := rows_cover inputRows_2_67 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_67, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_67

private def inputChunk_2_68 : List CausalView := [(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15])]

private def inputRows_2_68 : List (CausalView × Nat) := [((.truncated [8,9]),0),((.truncated [8,10]),0),((.truncated [8,11]),0),((.truncated [8,12]),0),((.truncated [8,13]),0),((.truncated [8,14]),0),((.truncated [8,15]),0),((.truncated [8,16]),0),((.truncated [8,17]),0),((.truncated [8,18]),0),((.truncated [9,0]),0),((.truncated [9,1]),0),((.truncated [9,2]),0),((.truncated [9,3]),0),((.truncated [9,4]),0),((.truncated [9,5]),0),((.truncated [9,6]),0),((.truncated [9,7]),0),((.truncated [9,8]),0),((.truncated [9,9]),0),((.truncated [9,10]),0),((.truncated [9,11]),0),((.truncated [9,12]),0),((.truncated [9,13]),0),((.truncated [9,14]),0),((.truncated [9,15]),0),((.truncated [9,16]),0),((.truncated [9,17]),0),((.truncated [9,18]),0),((.truncated [10,0]),0),((.truncated [10,1]),0),((.truncated [10,2]),0),((.truncated [10,3]),0),((.truncated [10,4]),0),((.truncated [10,5]),0),((.truncated [10,6]),0),((.truncated [10,7]),0),((.truncated [10,8]),0),((.truncated [10,9]),0),((.truncated [10,10]),0),((.truncated [10,11]),0),((.truncated [10,12]),0),((.truncated [10,13]),0),((.truncated [10,14]),0),((.truncated [10,15]),0),((.truncated [10,16]),0),((.truncated [10,17]),0),((.truncated [10,18]),0),((.truncated [11,0]),0),((.truncated [11,1]),0),((.truncated [11,2]),0),((.truncated [11,3]),0),((.truncated [11,4]),0),((.truncated [11,5]),0),((.truncated [11,6]),0),((.truncated [11,7]),0),((.truncated [11,8]),0),((.truncated [11,9]),0),((.truncated [11,10]),0),((.truncated [11,11]),0),((.truncated [11,12]),0),((.truncated [11,13]),0),((.truncated [11,14]),0),((.truncated [11,15]),0)]

private theorem prefix_check_2_68 :
    inputChunk_2_68.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_68.map Prod.fst = inputChunk_2_68 := by decide
  have hh := rows_cover inputRows_2_68 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_68, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_68

private def inputChunk_2_69 : List CausalView := [(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,0]),(.truncated [12,1]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [13,18]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3])]

private def inputRows_2_69 : List (CausalView × Nat) := [((.truncated [11,16]),0),((.truncated [11,17]),0),((.truncated [11,18]),0),((.truncated [12,0]),0),((.truncated [12,1]),0),((.truncated [12,2]),0),((.truncated [12,3]),0),((.truncated [12,4]),0),((.truncated [12,5]),0),((.truncated [12,6]),0),((.truncated [12,7]),0),((.truncated [12,8]),0),((.truncated [12,9]),0),((.truncated [12,10]),0),((.truncated [12,11]),0),((.truncated [12,12]),0),((.truncated [12,13]),0),((.truncated [12,14]),0),((.truncated [12,15]),0),((.truncated [12,16]),0),((.truncated [12,17]),0),((.truncated [12,18]),0),((.truncated [13,0]),1),((.truncated [13,1]),44),((.truncated [13,2]),45),((.truncated [13,3]),46),((.truncated [13,4]),47),((.truncated [13,5]),48),((.truncated [13,6]),49),((.truncated [13,7]),50),((.truncated [13,8]),51),((.truncated [13,9]),52),((.truncated [13,10]),53),((.truncated [13,11]),54),((.truncated [13,12]),55),((.truncated [13,13]),56),((.truncated [13,14]),57),((.truncated [13,15]),58),((.truncated [13,16]),59),((.truncated [13,17]),60),((.truncated [13,18]),61),((.truncated [14,0]),62),((.truncated [14,1]),63),((.truncated [14,2]),64),((.truncated [14,3]),43),((.truncated [14,4]),0),((.truncated [14,5]),0),((.truncated [14,6]),0),((.truncated [14,7]),0),((.truncated [14,8]),0),((.truncated [14,9]),0),((.truncated [14,10]),0),((.truncated [14,11]),0),((.truncated [14,12]),0),((.truncated [14,13]),0),((.truncated [14,14]),0),((.truncated [14,15]),0),((.truncated [14,16]),0),((.truncated [14,17]),0),((.truncated [14,18]),0),((.truncated [15,0]),0),((.truncated [15,1]),0),((.truncated [15,2]),0),((.truncated [15,3]),0)]

private theorem prefix_check_2_69 :
    inputChunk_2_69.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_69.map Prod.fst = inputChunk_2_69 := by decide
  have hh := rows_cover inputRows_2_69 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_69, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_69

private def inputChunk_2_70 : List CausalView := [(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15]),(.truncated [16,16]),(.truncated [16,17]),(.truncated [16,18]),(.truncated [17,0]),(.truncated [17,1]),(.truncated [17,2]),(.truncated [17,3]),(.truncated [17,4]),(.truncated [17,5]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,4]),(.truncated [18,5]),(.truncated [18,6]),(.truncated [18,7]),(.truncated [18,8]),(.truncated [18,9]),(.truncated [18,10])]

private def inputRows_2_70 : List (CausalView × Nat) := [((.truncated [15,4]),0),((.truncated [15,5]),0),((.truncated [15,6]),0),((.truncated [15,7]),0),((.truncated [15,8]),0),((.truncated [15,9]),0),((.truncated [15,10]),0),((.truncated [15,11]),0),((.truncated [15,12]),0),((.truncated [15,13]),0),((.truncated [15,14]),0),((.truncated [15,15]),0),((.truncated [15,16]),0),((.truncated [15,17]),0),((.truncated [15,18]),0),((.truncated [16,0]),0),((.truncated [16,1]),0),((.truncated [16,2]),0),((.truncated [16,3]),0),((.truncated [16,4]),0),((.truncated [16,5]),0),((.truncated [16,6]),0),((.truncated [16,7]),0),((.truncated [16,8]),0),((.truncated [16,9]),0),((.truncated [16,10]),0),((.truncated [16,11]),0),((.truncated [16,12]),0),((.truncated [16,13]),0),((.truncated [16,14]),0),((.truncated [16,15]),0),((.truncated [16,16]),0),((.truncated [16,17]),0),((.truncated [16,18]),0),((.truncated [17,0]),0),((.truncated [17,1]),0),((.truncated [17,2]),0),((.truncated [17,3]),0),((.truncated [17,4]),0),((.truncated [17,5]),0),((.truncated [17,6]),0),((.truncated [17,7]),0),((.truncated [17,8]),0),((.truncated [17,9]),0),((.truncated [17,10]),0),((.truncated [17,11]),0),((.truncated [17,12]),0),((.truncated [17,13]),0),((.truncated [17,14]),0),((.truncated [17,15]),0),((.truncated [17,16]),0),((.truncated [17,17]),0),((.truncated [17,18]),0),((.truncated [18,0]),0),((.truncated [18,1]),0),((.truncated [18,2]),0),((.truncated [18,3]),0),((.truncated [18,4]),0),((.truncated [18,5]),0),((.truncated [18,6]),0),((.truncated [18,7]),0),((.truncated [18,8]),0),((.truncated [18,9]),0),((.truncated [18,10]),0)]

private theorem prefix_check_2_70 :
    inputChunk_2_70.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_70.map Prod.fst = inputChunk_2_70 := by decide
  have hh := rows_cover inputRows_2_70 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_70, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_70

private def inputChunk_2_71 : List CausalView := [(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

private def inputRows_2_71 : List (CausalView × Nat) := [((.truncated [18,11]),0),((.truncated [18,12]),0),((.truncated [18,13]),0),((.truncated [18,14]),0),((.truncated [18,15]),0),((.truncated [18,16]),0),((.truncated [18,17]),0),((.truncated [18,18]),0)]

private theorem prefix_check_2_71 :
    inputChunk_2_71.all (prefixCovered prefixGroups_2 2) = true := by
  have hm : inputRows_2_71.map Prod.fst = inputChunk_2_71 := by decide
  have hh := rows_cover inputRows_2_71 (by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [inputRows_2_71, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide)
  simpa only [hm] using hh

#check prefix_check_2_71

private theorem input_family_two_shape
    (f : List Nat → List CausalView) (g : List Nat → CausalView) :
    ((List.range 3).flatMap (fun n => (digitWords n).flatMap f)) ++
      (digitWords 2).map g =
    (f [] ++ (List.range 19).flatMap (fun a => f [a])) ++
      ((List.range 19).flatMap (fun a =>
        (List.range 19).flatMap (fun b => f [a,b]))) ++
      ((List.range 19).flatMap (fun a =>
        (List.range 19).map (fun b => g [a,b]))) := by
  have hsingle (h : Nat → CausalView) (xs : List Nat) :
      xs.flatMap (fun x => [h x]) = xs.map h := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change h x :: xs.flatMap (fun y => [h y]) = h x :: xs.map h
      exact congrArg (List.cons (h x)) ih
  have hr : List.range 3 = [0,1,2] := by decide
  rw [hr]
  simp only [digitWords, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.flatMap_map,
    List.flatMap_singleton, List.map_flatMap, List.map_map,
    List.flatMap_assoc, List.append_nil, List.append_assoc, hsingle]

#check input_family_two_shape

private theorem input_range_nineteen {α : Type} (f : Nat → List α) :
    (List.range 19).flatMap f =
      f 0 ++ f 1 ++ f 2 ++ f 3 ++ f 4 ++ f 5 ++ f 6 ++ f 7 ++ f 8 ++ f 9 ++ f 10 ++ f 11 ++ f 12 ++ f 13 ++ f 14 ++ f 15 ++ f 16 ++ f 17 ++ f 18 := by
  have hr : List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  rw [hr]
  simp only [List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc]

#check input_range_nineteen

private def inputBlock_2_0 : List CausalView :=
  boundedCenters.map (fun c => CausalView.full [] c)

private def inputBlock_2_1 : List CausalView :=
  (List.range 19).flatMap (fun a => boundedCenters.map (fun c => CausalView.full [a] c))

private def inputBlock_2_2 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [0,b] c))

private def inputBlock_2_3 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [1,b] c))

private def inputBlock_2_4 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [2,b] c))

private def inputBlock_2_5 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [3,b] c))

private def inputBlock_2_6 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [4,b] c))

private def inputBlock_2_7 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [5,b] c))

private def inputBlock_2_8 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [6,b] c))

private def inputBlock_2_9 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [7,b] c))

private def inputBlock_2_10 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [8,b] c))

private def inputBlock_2_11 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [9,b] c))

private def inputBlock_2_12 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [10,b] c))

private def inputBlock_2_13 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [11,b] c))

private def inputBlock_2_14 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [12,b] c))

private def inputBlock_2_15 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [13,b] c))

private def inputBlock_2_16 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [14,b] c))

private def inputBlock_2_17 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [15,b] c))

private def inputBlock_2_18 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [16,b] c))

private def inputBlock_2_19 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [17,b] c))

private def inputBlock_2_20 : List CausalView :=
  (List.range 19).flatMap (fun b => boundedCenters.map (fun c => CausalView.full [18,b] c))

private def inputBlock_2_21 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [0,b])

private def inputBlock_2_22 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [1,b])

private def inputBlock_2_23 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [2,b])

private def inputBlock_2_24 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [3,b])

private def inputBlock_2_25 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [4,b])

private def inputBlock_2_26 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [5,b])

private def inputBlock_2_27 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [6,b])

private def inputBlock_2_28 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [7,b])

private def inputBlock_2_29 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [8,b])

private def inputBlock_2_30 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [9,b])

private def inputBlock_2_31 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [10,b])

private def inputBlock_2_32 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [11,b])

private def inputBlock_2_33 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [12,b])

private def inputBlock_2_34 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [13,b])

private def inputBlock_2_35 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [14,b])

private def inputBlock_2_36 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [15,b])

private def inputBlock_2_37 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [16,b])

private def inputBlock_2_38 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [17,b])

private def inputBlock_2_39 : List CausalView :=
  (List.range 19).map (fun b => CausalView.truncated [18,b])

private theorem input_family_blocks :
    boundedViews 2 = inputBlock_2_0 ++ inputBlock_2_1 ++ inputBlock_2_2 ++ inputBlock_2_3 ++ inputBlock_2_4 ++ inputBlock_2_5 ++ inputBlock_2_6 ++ inputBlock_2_7 ++ inputBlock_2_8 ++ inputBlock_2_9 ++ inputBlock_2_10 ++ inputBlock_2_11 ++ inputBlock_2_12 ++ inputBlock_2_13 ++ inputBlock_2_14 ++ inputBlock_2_15 ++ inputBlock_2_16 ++ inputBlock_2_17 ++ inputBlock_2_18 ++ inputBlock_2_19 ++ inputBlock_2_20 ++ inputBlock_2_21 ++ inputBlock_2_22 ++ inputBlock_2_23 ++ inputBlock_2_24 ++ inputBlock_2_25 ++ inputBlock_2_26 ++ inputBlock_2_27 ++ inputBlock_2_28 ++ inputBlock_2_29 ++ inputBlock_2_30 ++ inputBlock_2_31 ++ inputBlock_2_32 ++ inputBlock_2_33 ++ inputBlock_2_34 ++ inputBlock_2_35 ++ inputBlock_2_36 ++ inputBlock_2_37 ++ inputBlock_2_38 ++ inputBlock_2_39 := by
  unfold boundedViews
  rw [input_family_two_shape]
  rw [input_range_nineteen (fun a =>
    (List.range 19).flatMap (fun b =>
      boundedCenters.map (fun c => CausalView.full [a,b] c)))]
  rw [input_range_nineteen (fun a =>
    (List.range 19).map (fun b => CausalView.truncated [a,b]))]
  change (inputBlock_2_0 ++ inputBlock_2_1) ++
    (inputBlock_2_2 ++ inputBlock_2_3 ++ inputBlock_2_4 ++ inputBlock_2_5 ++ inputBlock_2_6 ++ inputBlock_2_7 ++ inputBlock_2_8 ++ inputBlock_2_9 ++ inputBlock_2_10 ++ inputBlock_2_11 ++ inputBlock_2_12 ++ inputBlock_2_13 ++ inputBlock_2_14 ++ inputBlock_2_15 ++ inputBlock_2_16 ++ inputBlock_2_17 ++ inputBlock_2_18 ++ inputBlock_2_19 ++ inputBlock_2_20) ++
    (inputBlock_2_21 ++ inputBlock_2_22 ++ inputBlock_2_23 ++ inputBlock_2_24 ++ inputBlock_2_25 ++ inputBlock_2_26 ++ inputBlock_2_27 ++ inputBlock_2_28 ++ inputBlock_2_29 ++ inputBlock_2_30 ++ inputBlock_2_31 ++ inputBlock_2_32 ++ inputBlock_2_33 ++ inputBlock_2_34 ++ inputBlock_2_35 ++ inputBlock_2_36 ++ inputBlock_2_37 ++ inputBlock_2_38 ++ inputBlock_2_39) = _
  simp only [List.append_assoc]

#check input_family_blocks

private def inputSegment_2_0 : List CausalView :=
  (inputChunk_2_0.drop 0).take 11

private def inputSegment_2_1 : List CausalView :=
  (inputChunk_2_0.drop 11).take 53

private def inputSegment_2_2 : List CausalView :=
  (inputChunk_2_1.drop 0).take 64

private def inputSegment_2_3 : List CausalView :=
  (inputChunk_2_2.drop 0).take 64

private def inputSegment_2_4 : List CausalView :=
  (inputChunk_2_3.drop 0).take 28

private def inputSegment_2_5 : List CausalView :=
  (inputChunk_2_3.drop 28).take 36

private def inputSegment_2_6 : List CausalView :=
  (inputChunk_2_4.drop 0).take 64

private def inputSegment_2_7 : List CausalView :=
  (inputChunk_2_5.drop 0).take 64

private def inputSegment_2_8 : List CausalView :=
  (inputChunk_2_6.drop 0).take 45

private def inputSegment_2_9 : List CausalView :=
  (inputChunk_2_6.drop 45).take 19

private def inputSegment_2_10 : List CausalView :=
  (inputChunk_2_7.drop 0).take 64

private def inputSegment_2_11 : List CausalView :=
  (inputChunk_2_8.drop 0).take 64

private def inputSegment_2_12 : List CausalView :=
  (inputChunk_2_9.drop 0).take 62

private def inputSegment_2_13 : List CausalView :=
  (inputChunk_2_9.drop 62).take 2

private def inputSegment_2_14 : List CausalView :=
  (inputChunk_2_10.drop 0).take 64

private def inputSegment_2_15 : List CausalView :=
  (inputChunk_2_11.drop 0).take 64

private def inputSegment_2_16 : List CausalView :=
  (inputChunk_2_12.drop 0).take 64

private def inputSegment_2_17 : List CausalView :=
  (inputChunk_2_13.drop 0).take 15

private def inputSegment_2_18 : List CausalView :=
  (inputChunk_2_13.drop 15).take 49

private def inputSegment_2_19 : List CausalView :=
  (inputChunk_2_14.drop 0).take 64

private def inputSegment_2_20 : List CausalView :=
  (inputChunk_2_15.drop 0).take 64

private def inputSegment_2_21 : List CausalView :=
  (inputChunk_2_16.drop 0).take 32

private def inputSegment_2_22 : List CausalView :=
  (inputChunk_2_16.drop 32).take 32

private def inputSegment_2_23 : List CausalView :=
  (inputChunk_2_17.drop 0).take 64

private def inputSegment_2_24 : List CausalView :=
  (inputChunk_2_18.drop 0).take 64

private def inputSegment_2_25 : List CausalView :=
  (inputChunk_2_19.drop 0).take 49

private def inputSegment_2_26 : List CausalView :=
  (inputChunk_2_19.drop 49).take 15

private def inputSegment_2_27 : List CausalView :=
  (inputChunk_2_20.drop 0).take 64

private def inputSegment_2_28 : List CausalView :=
  (inputChunk_2_21.drop 0).take 64

private def inputSegment_2_29 : List CausalView :=
  (inputChunk_2_22.drop 0).take 64

private def inputSegment_2_30 : List CausalView :=
  (inputChunk_2_23.drop 0).take 2

private def inputSegment_2_31 : List CausalView :=
  (inputChunk_2_23.drop 2).take 62

private def inputSegment_2_32 : List CausalView :=
  (inputChunk_2_24.drop 0).take 64

private def inputSegment_2_33 : List CausalView :=
  (inputChunk_2_25.drop 0).take 64

private def inputSegment_2_34 : List CausalView :=
  (inputChunk_2_26.drop 0).take 19

private def inputSegment_2_35 : List CausalView :=
  (inputChunk_2_26.drop 19).take 45

private def inputSegment_2_36 : List CausalView :=
  (inputChunk_2_27.drop 0).take 64

private def inputSegment_2_37 : List CausalView :=
  (inputChunk_2_28.drop 0).take 64

private def inputSegment_2_38 : List CausalView :=
  (inputChunk_2_29.drop 0).take 36

private def inputSegment_2_39 : List CausalView :=
  (inputChunk_2_29.drop 36).take 28

private def inputSegment_2_40 : List CausalView :=
  (inputChunk_2_30.drop 0).take 64

private def inputSegment_2_41 : List CausalView :=
  (inputChunk_2_31.drop 0).take 64

private def inputSegment_2_42 : List CausalView :=
  (inputChunk_2_32.drop 0).take 53

private def inputSegment_2_43 : List CausalView :=
  (inputChunk_2_32.drop 53).take 11

private def inputSegment_2_44 : List CausalView :=
  (inputChunk_2_33.drop 0).take 64

private def inputSegment_2_45 : List CausalView :=
  (inputChunk_2_34.drop 0).take 64

private def inputSegment_2_46 : List CausalView :=
  (inputChunk_2_35.drop 0).take 64

private def inputSegment_2_47 : List CausalView :=
  (inputChunk_2_36.drop 0).take 6

private def inputSegment_2_48 : List CausalView :=
  (inputChunk_2_36.drop 6).take 58

private def inputSegment_2_49 : List CausalView :=
  (inputChunk_2_37.drop 0).take 64

private def inputSegment_2_50 : List CausalView :=
  (inputChunk_2_38.drop 0).take 64

private def inputSegment_2_51 : List CausalView :=
  (inputChunk_2_39.drop 0).take 23

private def inputSegment_2_52 : List CausalView :=
  (inputChunk_2_39.drop 23).take 41

private def inputSegment_2_53 : List CausalView :=
  (inputChunk_2_40.drop 0).take 64

private def inputSegment_2_54 : List CausalView :=
  (inputChunk_2_41.drop 0).take 64

private def inputSegment_2_55 : List CausalView :=
  (inputChunk_2_42.drop 0).take 40

private def inputSegment_2_56 : List CausalView :=
  (inputChunk_2_42.drop 40).take 24

private def inputSegment_2_57 : List CausalView :=
  (inputChunk_2_43.drop 0).take 64

private def inputSegment_2_58 : List CausalView :=
  (inputChunk_2_44.drop 0).take 64

private def inputSegment_2_59 : List CausalView :=
  (inputChunk_2_45.drop 0).take 57

private def inputSegment_2_60 : List CausalView :=
  (inputChunk_2_45.drop 57).take 7

private def inputSegment_2_61 : List CausalView :=
  (inputChunk_2_46.drop 0).take 64

private def inputSegment_2_62 : List CausalView :=
  (inputChunk_2_47.drop 0).take 64

private def inputSegment_2_63 : List CausalView :=
  (inputChunk_2_48.drop 0).take 64

private def inputSegment_2_64 : List CausalView :=
  (inputChunk_2_49.drop 0).take 10

private def inputSegment_2_65 : List CausalView :=
  (inputChunk_2_49.drop 10).take 54

private def inputSegment_2_66 : List CausalView :=
  (inputChunk_2_50.drop 0).take 64

private def inputSegment_2_67 : List CausalView :=
  (inputChunk_2_51.drop 0).take 64

private def inputSegment_2_68 : List CausalView :=
  (inputChunk_2_52.drop 0).take 27

private def inputSegment_2_69 : List CausalView :=
  (inputChunk_2_52.drop 27).take 37

private def inputSegment_2_70 : List CausalView :=
  (inputChunk_2_53.drop 0).take 64

private def inputSegment_2_71 : List CausalView :=
  (inputChunk_2_54.drop 0).take 64

private def inputSegment_2_72 : List CausalView :=
  (inputChunk_2_55.drop 0).take 44

private def inputSegment_2_73 : List CausalView :=
  (inputChunk_2_55.drop 44).take 20

private def inputSegment_2_74 : List CausalView :=
  (inputChunk_2_56.drop 0).take 64

private def inputSegment_2_75 : List CausalView :=
  (inputChunk_2_57.drop 0).take 64

private def inputSegment_2_76 : List CausalView :=
  (inputChunk_2_58.drop 0).take 61

private def inputSegment_2_77 : List CausalView :=
  (inputChunk_2_58.drop 61).take 3

private def inputSegment_2_78 : List CausalView :=
  (inputChunk_2_59.drop 0).take 64

private def inputSegment_2_79 : List CausalView :=
  (inputChunk_2_60.drop 0).take 64

private def inputSegment_2_80 : List CausalView :=
  (inputChunk_2_61.drop 0).take 64

private def inputSegment_2_81 : List CausalView :=
  (inputChunk_2_62.drop 0).take 14

private def inputSegment_2_82 : List CausalView :=
  (inputChunk_2_62.drop 14).take 50

private def inputSegment_2_83 : List CausalView :=
  (inputChunk_2_63.drop 0).take 64

private def inputSegment_2_84 : List CausalView :=
  (inputChunk_2_64.drop 0).take 64

private def inputSegment_2_85 : List CausalView :=
  (inputChunk_2_65.drop 0).take 31

private def inputSegment_2_86 : List CausalView :=
  (inputChunk_2_65.drop 31).take 19

private def inputSegment_2_87 : List CausalView :=
  (inputChunk_2_65.drop 50).take 14

private def inputSegment_2_88 : List CausalView :=
  (inputChunk_2_66.drop 0).take 5

private def inputSegment_2_89 : List CausalView :=
  (inputChunk_2_66.drop 5).take 19

private def inputSegment_2_90 : List CausalView :=
  (inputChunk_2_66.drop 24).take 19

private def inputSegment_2_91 : List CausalView :=
  (inputChunk_2_66.drop 43).take 19

private def inputSegment_2_92 : List CausalView :=
  (inputChunk_2_66.drop 62).take 2

private def inputSegment_2_93 : List CausalView :=
  (inputChunk_2_67.drop 0).take 17

private def inputSegment_2_94 : List CausalView :=
  (inputChunk_2_67.drop 17).take 19

private def inputSegment_2_95 : List CausalView :=
  (inputChunk_2_67.drop 36).take 19

private def inputSegment_2_96 : List CausalView :=
  (inputChunk_2_67.drop 55).take 9

private def inputSegment_2_97 : List CausalView :=
  (inputChunk_2_68.drop 0).take 10

private def inputSegment_2_98 : List CausalView :=
  (inputChunk_2_68.drop 10).take 19

private def inputSegment_2_99 : List CausalView :=
  (inputChunk_2_68.drop 29).take 19

private def inputSegment_2_100 : List CausalView :=
  (inputChunk_2_68.drop 48).take 16

private def inputSegment_2_101 : List CausalView :=
  (inputChunk_2_69.drop 0).take 3

private def inputSegment_2_102 : List CausalView :=
  (inputChunk_2_69.drop 3).take 19

private def inputSegment_2_103 : List CausalView :=
  (inputChunk_2_69.drop 22).take 19

private def inputSegment_2_104 : List CausalView :=
  (inputChunk_2_69.drop 41).take 19

private def inputSegment_2_105 : List CausalView :=
  (inputChunk_2_69.drop 60).take 4

private def inputSegment_2_106 : List CausalView :=
  (inputChunk_2_70.drop 0).take 15

private def inputSegment_2_107 : List CausalView :=
  (inputChunk_2_70.drop 15).take 19

private def inputSegment_2_108 : List CausalView :=
  (inputChunk_2_70.drop 34).take 19

private def inputSegment_2_109 : List CausalView :=
  (inputChunk_2_70.drop 53).take 11

private def inputSegment_2_110 : List CausalView :=
  (inputChunk_2_71.drop 0).take 8

private theorem input_block_split_2_0 :
    inputBlock_2_0 = inputSegment_2_0 := by decide

#check input_block_split_2_0

private theorem input_block_split_2_1 :
    inputBlock_2_1 = inputSegment_2_1 ++ inputSegment_2_2 ++ inputSegment_2_3 ++ inputSegment_2_4 := by decide

#check input_block_split_2_1

private theorem input_block_split_2_2 :
    inputBlock_2_2 = inputSegment_2_5 ++ inputSegment_2_6 ++ inputSegment_2_7 ++ inputSegment_2_8 := by decide

#check input_block_split_2_2

private theorem input_block_split_2_3 :
    inputBlock_2_3 = inputSegment_2_9 ++ inputSegment_2_10 ++ inputSegment_2_11 ++ inputSegment_2_12 := by decide

#check input_block_split_2_3

private theorem input_block_split_2_4 :
    inputBlock_2_4 = inputSegment_2_13 ++ inputSegment_2_14 ++ inputSegment_2_15 ++ inputSegment_2_16 ++ inputSegment_2_17 := by decide

#check input_block_split_2_4

private theorem input_block_split_2_5 :
    inputBlock_2_5 = inputSegment_2_18 ++ inputSegment_2_19 ++ inputSegment_2_20 ++ inputSegment_2_21 := by decide

#check input_block_split_2_5

private theorem input_block_split_2_6 :
    inputBlock_2_6 = inputSegment_2_22 ++ inputSegment_2_23 ++ inputSegment_2_24 ++ inputSegment_2_25 := by decide

#check input_block_split_2_6

private theorem input_block_split_2_7 :
    inputBlock_2_7 = inputSegment_2_26 ++ inputSegment_2_27 ++ inputSegment_2_28 ++ inputSegment_2_29 ++ inputSegment_2_30 := by decide

#check input_block_split_2_7

private theorem input_block_split_2_8 :
    inputBlock_2_8 = inputSegment_2_31 ++ inputSegment_2_32 ++ inputSegment_2_33 ++ inputSegment_2_34 := by decide

#check input_block_split_2_8

private theorem input_block_split_2_9 :
    inputBlock_2_9 = inputSegment_2_35 ++ inputSegment_2_36 ++ inputSegment_2_37 ++ inputSegment_2_38 := by decide

#check input_block_split_2_9

private theorem input_block_split_2_10 :
    inputBlock_2_10 = inputSegment_2_39 ++ inputSegment_2_40 ++ inputSegment_2_41 ++ inputSegment_2_42 := by decide

#check input_block_split_2_10

private theorem input_block_split_2_11 :
    inputBlock_2_11 = inputSegment_2_43 ++ inputSegment_2_44 ++ inputSegment_2_45 ++ inputSegment_2_46 ++ inputSegment_2_47 := by decide

#check input_block_split_2_11

private theorem input_block_split_2_12 :
    inputBlock_2_12 = inputSegment_2_48 ++ inputSegment_2_49 ++ inputSegment_2_50 ++ inputSegment_2_51 := by decide

#check input_block_split_2_12

private theorem input_block_split_2_13 :
    inputBlock_2_13 = inputSegment_2_52 ++ inputSegment_2_53 ++ inputSegment_2_54 ++ inputSegment_2_55 := by decide

#check input_block_split_2_13

private theorem input_block_split_2_14 :
    inputBlock_2_14 = inputSegment_2_56 ++ inputSegment_2_57 ++ inputSegment_2_58 ++ inputSegment_2_59 := by decide

#check input_block_split_2_14

private theorem input_block_split_2_15 :
    inputBlock_2_15 = inputSegment_2_60 ++ inputSegment_2_61 ++ inputSegment_2_62 ++ inputSegment_2_63 ++ inputSegment_2_64 := by decide

#check input_block_split_2_15

private theorem input_block_split_2_16 :
    inputBlock_2_16 = inputSegment_2_65 ++ inputSegment_2_66 ++ inputSegment_2_67 ++ inputSegment_2_68 := by decide

#check input_block_split_2_16

private theorem input_block_split_2_17 :
    inputBlock_2_17 = inputSegment_2_69 ++ inputSegment_2_70 ++ inputSegment_2_71 ++ inputSegment_2_72 := by decide

#check input_block_split_2_17

private theorem input_block_split_2_18 :
    inputBlock_2_18 = inputSegment_2_73 ++ inputSegment_2_74 ++ inputSegment_2_75 ++ inputSegment_2_76 := by decide

#check input_block_split_2_18

private theorem input_block_split_2_19 :
    inputBlock_2_19 = inputSegment_2_77 ++ inputSegment_2_78 ++ inputSegment_2_79 ++ inputSegment_2_80 ++ inputSegment_2_81 := by decide

#check input_block_split_2_19

private theorem input_block_split_2_20 :
    inputBlock_2_20 = inputSegment_2_82 ++ inputSegment_2_83 ++ inputSegment_2_84 ++ inputSegment_2_85 := by decide

#check input_block_split_2_20

private theorem input_block_split_2_21 :
    inputBlock_2_21 = inputSegment_2_86 := by decide

#check input_block_split_2_21

private theorem input_block_split_2_22 :
    inputBlock_2_22 = inputSegment_2_87 ++ inputSegment_2_88 := by decide

#check input_block_split_2_22

private theorem input_block_split_2_23 :
    inputBlock_2_23 = inputSegment_2_89 := by decide

#check input_block_split_2_23

private theorem input_block_split_2_24 :
    inputBlock_2_24 = inputSegment_2_90 := by decide

#check input_block_split_2_24

private theorem input_block_split_2_25 :
    inputBlock_2_25 = inputSegment_2_91 := by decide

#check input_block_split_2_25

private theorem input_block_split_2_26 :
    inputBlock_2_26 = inputSegment_2_92 ++ inputSegment_2_93 := by decide

#check input_block_split_2_26

private theorem input_block_split_2_27 :
    inputBlock_2_27 = inputSegment_2_94 := by decide

#check input_block_split_2_27

private theorem input_block_split_2_28 :
    inputBlock_2_28 = inputSegment_2_95 := by decide

#check input_block_split_2_28

private theorem input_block_split_2_29 :
    inputBlock_2_29 = inputSegment_2_96 ++ inputSegment_2_97 := by decide

#check input_block_split_2_29

private theorem input_block_split_2_30 :
    inputBlock_2_30 = inputSegment_2_98 := by decide

#check input_block_split_2_30

private theorem input_block_split_2_31 :
    inputBlock_2_31 = inputSegment_2_99 := by decide

#check input_block_split_2_31

private theorem input_block_split_2_32 :
    inputBlock_2_32 = inputSegment_2_100 ++ inputSegment_2_101 := by decide

#check input_block_split_2_32

private theorem input_block_split_2_33 :
    inputBlock_2_33 = inputSegment_2_102 := by decide

#check input_block_split_2_33

private theorem input_block_split_2_34 :
    inputBlock_2_34 = inputSegment_2_103 := by decide

#check input_block_split_2_34

private theorem input_block_split_2_35 :
    inputBlock_2_35 = inputSegment_2_104 := by decide

#check input_block_split_2_35

private theorem input_block_split_2_36 :
    inputBlock_2_36 = inputSegment_2_105 ++ inputSegment_2_106 := by decide

#check input_block_split_2_36

private theorem input_block_split_2_37 :
    inputBlock_2_37 = inputSegment_2_107 := by decide

#check input_block_split_2_37

private theorem input_block_split_2_38 :
    inputBlock_2_38 = inputSegment_2_108 := by decide

#check input_block_split_2_38

private theorem input_block_split_2_39 :
    inputBlock_2_39 = inputSegment_2_109 ++ inputSegment_2_110 := by decide

#check input_block_split_2_39

private theorem input_chunk_split_2_0 :
    inputChunk_2_0 = inputSegment_2_0 ++ inputSegment_2_1 := by decide

private theorem input_chunk_split_2_1 :
    inputChunk_2_1 = inputSegment_2_2 := by decide

private theorem input_chunk_split_2_2 :
    inputChunk_2_2 = inputSegment_2_3 := by decide

private theorem input_chunk_split_2_3 :
    inputChunk_2_3 = inputSegment_2_4 ++ inputSegment_2_5 := by decide

private theorem input_chunk_split_2_4 :
    inputChunk_2_4 = inputSegment_2_6 := by decide

private theorem input_chunk_split_2_5 :
    inputChunk_2_5 = inputSegment_2_7 := by decide

private theorem input_chunk_split_2_6 :
    inputChunk_2_6 = inputSegment_2_8 ++ inputSegment_2_9 := by decide

private theorem input_chunk_split_2_7 :
    inputChunk_2_7 = inputSegment_2_10 := by decide

private theorem input_chunk_split_2_8 :
    inputChunk_2_8 = inputSegment_2_11 := by decide

private theorem input_chunk_split_2_9 :
    inputChunk_2_9 = inputSegment_2_12 ++ inputSegment_2_13 := by decide

private theorem input_chunk_split_2_10 :
    inputChunk_2_10 = inputSegment_2_14 := by decide

private theorem input_chunk_split_2_11 :
    inputChunk_2_11 = inputSegment_2_15 := by decide

private theorem input_chunk_split_2_12 :
    inputChunk_2_12 = inputSegment_2_16 := by decide

private theorem input_chunk_split_2_13 :
    inputChunk_2_13 = inputSegment_2_17 ++ inputSegment_2_18 := by decide

private theorem input_chunk_split_2_14 :
    inputChunk_2_14 = inputSegment_2_19 := by decide

private theorem input_chunk_split_2_15 :
    inputChunk_2_15 = inputSegment_2_20 := by decide

private theorem input_chunk_split_2_16 :
    inputChunk_2_16 = inputSegment_2_21 ++ inputSegment_2_22 := by decide

private theorem input_chunk_split_2_17 :
    inputChunk_2_17 = inputSegment_2_23 := by decide

private theorem input_chunk_split_2_18 :
    inputChunk_2_18 = inputSegment_2_24 := by decide

private theorem input_chunk_split_2_19 :
    inputChunk_2_19 = inputSegment_2_25 ++ inputSegment_2_26 := by decide

private theorem input_chunk_split_2_20 :
    inputChunk_2_20 = inputSegment_2_27 := by decide

private theorem input_chunk_split_2_21 :
    inputChunk_2_21 = inputSegment_2_28 := by decide

private theorem input_chunk_split_2_22 :
    inputChunk_2_22 = inputSegment_2_29 := by decide

private theorem input_chunk_split_2_23 :
    inputChunk_2_23 = inputSegment_2_30 ++ inputSegment_2_31 := by decide

private theorem input_chunk_split_2_24 :
    inputChunk_2_24 = inputSegment_2_32 := by decide

private theorem input_chunk_split_2_25 :
    inputChunk_2_25 = inputSegment_2_33 := by decide

private theorem input_chunk_split_2_26 :
    inputChunk_2_26 = inputSegment_2_34 ++ inputSegment_2_35 := by decide

private theorem input_chunk_split_2_27 :
    inputChunk_2_27 = inputSegment_2_36 := by decide

private theorem input_chunk_split_2_28 :
    inputChunk_2_28 = inputSegment_2_37 := by decide

private theorem input_chunk_split_2_29 :
    inputChunk_2_29 = inputSegment_2_38 ++ inputSegment_2_39 := by decide

private theorem input_chunk_split_2_30 :
    inputChunk_2_30 = inputSegment_2_40 := by decide

private theorem input_chunk_split_2_31 :
    inputChunk_2_31 = inputSegment_2_41 := by decide

private theorem input_chunk_split_2_32 :
    inputChunk_2_32 = inputSegment_2_42 ++ inputSegment_2_43 := by decide

private theorem input_chunk_split_2_33 :
    inputChunk_2_33 = inputSegment_2_44 := by decide

private theorem input_chunk_split_2_34 :
    inputChunk_2_34 = inputSegment_2_45 := by decide

private theorem input_chunk_split_2_35 :
    inputChunk_2_35 = inputSegment_2_46 := by decide

private theorem input_chunk_split_2_36 :
    inputChunk_2_36 = inputSegment_2_47 ++ inputSegment_2_48 := by decide

private theorem input_chunk_split_2_37 :
    inputChunk_2_37 = inputSegment_2_49 := by decide

private theorem input_chunk_split_2_38 :
    inputChunk_2_38 = inputSegment_2_50 := by decide

private theorem input_chunk_split_2_39 :
    inputChunk_2_39 = inputSegment_2_51 ++ inputSegment_2_52 := by decide

private theorem input_chunk_split_2_40 :
    inputChunk_2_40 = inputSegment_2_53 := by decide

private theorem input_chunk_split_2_41 :
    inputChunk_2_41 = inputSegment_2_54 := by decide

private theorem input_chunk_split_2_42 :
    inputChunk_2_42 = inputSegment_2_55 ++ inputSegment_2_56 := by decide

private theorem input_chunk_split_2_43 :
    inputChunk_2_43 = inputSegment_2_57 := by decide

private theorem input_chunk_split_2_44 :
    inputChunk_2_44 = inputSegment_2_58 := by decide

private theorem input_chunk_split_2_45 :
    inputChunk_2_45 = inputSegment_2_59 ++ inputSegment_2_60 := by decide

private theorem input_chunk_split_2_46 :
    inputChunk_2_46 = inputSegment_2_61 := by decide

private theorem input_chunk_split_2_47 :
    inputChunk_2_47 = inputSegment_2_62 := by decide

private theorem input_chunk_split_2_48 :
    inputChunk_2_48 = inputSegment_2_63 := by decide

private theorem input_chunk_split_2_49 :
    inputChunk_2_49 = inputSegment_2_64 ++ inputSegment_2_65 := by decide

private theorem input_chunk_split_2_50 :
    inputChunk_2_50 = inputSegment_2_66 := by decide

private theorem input_chunk_split_2_51 :
    inputChunk_2_51 = inputSegment_2_67 := by decide

private theorem input_chunk_split_2_52 :
    inputChunk_2_52 = inputSegment_2_68 ++ inputSegment_2_69 := by decide

private theorem input_chunk_split_2_53 :
    inputChunk_2_53 = inputSegment_2_70 := by decide

private theorem input_chunk_split_2_54 :
    inputChunk_2_54 = inputSegment_2_71 := by decide

private theorem input_chunk_split_2_55 :
    inputChunk_2_55 = inputSegment_2_72 ++ inputSegment_2_73 := by decide

private theorem input_chunk_split_2_56 :
    inputChunk_2_56 = inputSegment_2_74 := by decide

private theorem input_chunk_split_2_57 :
    inputChunk_2_57 = inputSegment_2_75 := by decide

private theorem input_chunk_split_2_58 :
    inputChunk_2_58 = inputSegment_2_76 ++ inputSegment_2_77 := by decide

private theorem input_chunk_split_2_59 :
    inputChunk_2_59 = inputSegment_2_78 := by decide

private theorem input_chunk_split_2_60 :
    inputChunk_2_60 = inputSegment_2_79 := by decide

private theorem input_chunk_split_2_61 :
    inputChunk_2_61 = inputSegment_2_80 := by decide

private theorem input_chunk_split_2_62 :
    inputChunk_2_62 = inputSegment_2_81 ++ inputSegment_2_82 := by decide

private theorem input_chunk_split_2_63 :
    inputChunk_2_63 = inputSegment_2_83 := by decide

private theorem input_chunk_split_2_64 :
    inputChunk_2_64 = inputSegment_2_84 := by decide

private theorem input_chunk_split_2_65 :
    inputChunk_2_65 = inputSegment_2_85 ++ inputSegment_2_86 ++ inputSegment_2_87 := by decide

private theorem input_chunk_split_2_66 :
    inputChunk_2_66 = inputSegment_2_88 ++ inputSegment_2_89 ++ inputSegment_2_90 ++ inputSegment_2_91 ++ inputSegment_2_92 := by decide

private theorem input_chunk_split_2_67 :
    inputChunk_2_67 = inputSegment_2_93 ++ inputSegment_2_94 ++ inputSegment_2_95 ++ inputSegment_2_96 := by decide

private theorem input_chunk_split_2_68 :
    inputChunk_2_68 = inputSegment_2_97 ++ inputSegment_2_98 ++ inputSegment_2_99 ++ inputSegment_2_100 := by decide

private theorem input_chunk_split_2_69 :
    inputChunk_2_69 = inputSegment_2_101 ++ inputSegment_2_102 ++ inputSegment_2_103 ++ inputSegment_2_104 ++ inputSegment_2_105 := by decide

private theorem input_chunk_split_2_70 :
    inputChunk_2_70 = inputSegment_2_106 ++ inputSegment_2_107 ++ inputSegment_2_108 ++ inputSegment_2_109 := by decide

private theorem input_chunk_split_2_71 :
    inputChunk_2_71 = inputSegment_2_110 := by decide

#check input_chunk_split_2_71

private theorem input_split_2 : boundedViews 2 =
    inputChunk_2_0 ++
    inputChunk_2_1 ++
    inputChunk_2_2 ++
    inputChunk_2_3 ++
    inputChunk_2_4 ++
    inputChunk_2_5 ++
    inputChunk_2_6 ++
    inputChunk_2_7 ++
    inputChunk_2_8 ++
    inputChunk_2_9 ++
    inputChunk_2_10 ++
    inputChunk_2_11 ++
    inputChunk_2_12 ++
    inputChunk_2_13 ++
    inputChunk_2_14 ++
    inputChunk_2_15 ++
    inputChunk_2_16 ++
    inputChunk_2_17 ++
    inputChunk_2_18 ++
    inputChunk_2_19 ++
    inputChunk_2_20 ++
    inputChunk_2_21 ++
    inputChunk_2_22 ++
    inputChunk_2_23 ++
    inputChunk_2_24 ++
    inputChunk_2_25 ++
    inputChunk_2_26 ++
    inputChunk_2_27 ++
    inputChunk_2_28 ++
    inputChunk_2_29 ++
    inputChunk_2_30 ++
    inputChunk_2_31 ++
    inputChunk_2_32 ++
    inputChunk_2_33 ++
    inputChunk_2_34 ++
    inputChunk_2_35 ++
    inputChunk_2_36 ++
    inputChunk_2_37 ++
    inputChunk_2_38 ++
    inputChunk_2_39 ++
    inputChunk_2_40 ++
    inputChunk_2_41 ++
    inputChunk_2_42 ++
    inputChunk_2_43 ++
    inputChunk_2_44 ++
    inputChunk_2_45 ++
    inputChunk_2_46 ++
    inputChunk_2_47 ++
    inputChunk_2_48 ++
    inputChunk_2_49 ++
    inputChunk_2_50 ++
    inputChunk_2_51 ++
    inputChunk_2_52 ++
    inputChunk_2_53 ++
    inputChunk_2_54 ++
    inputChunk_2_55 ++
    inputChunk_2_56 ++
    inputChunk_2_57 ++
    inputChunk_2_58 ++
    inputChunk_2_59 ++
    inputChunk_2_60 ++
    inputChunk_2_61 ++
    inputChunk_2_62 ++
    inputChunk_2_63 ++
    inputChunk_2_64 ++
    inputChunk_2_65 ++
    inputChunk_2_66 ++
    inputChunk_2_67 ++
    inputChunk_2_68 ++
    inputChunk_2_69 ++
    inputChunk_2_70 ++
    inputChunk_2_71 := by
  rw [input_family_blocks]
  simp only [input_block_split_2_0,input_block_split_2_1,input_block_split_2_2,input_block_split_2_3,input_block_split_2_4,input_block_split_2_5,input_block_split_2_6,input_block_split_2_7,input_block_split_2_8,input_block_split_2_9,input_block_split_2_10,input_block_split_2_11,input_block_split_2_12,input_block_split_2_13,input_block_split_2_14,input_block_split_2_15,input_block_split_2_16,input_block_split_2_17,input_block_split_2_18,input_block_split_2_19,input_block_split_2_20,input_block_split_2_21,input_block_split_2_22,input_block_split_2_23,input_block_split_2_24,input_block_split_2_25,input_block_split_2_26,input_block_split_2_27,input_block_split_2_28,input_block_split_2_29,input_block_split_2_30,input_block_split_2_31,input_block_split_2_32,input_block_split_2_33,input_block_split_2_34,input_block_split_2_35,input_block_split_2_36,input_block_split_2_37,input_block_split_2_38,input_block_split_2_39,input_chunk_split_2_0,input_chunk_split_2_1,input_chunk_split_2_2,input_chunk_split_2_3,input_chunk_split_2_4,input_chunk_split_2_5,input_chunk_split_2_6,input_chunk_split_2_7,input_chunk_split_2_8,input_chunk_split_2_9,input_chunk_split_2_10,input_chunk_split_2_11,input_chunk_split_2_12,input_chunk_split_2_13,input_chunk_split_2_14,input_chunk_split_2_15,input_chunk_split_2_16,input_chunk_split_2_17,input_chunk_split_2_18,input_chunk_split_2_19,input_chunk_split_2_20,input_chunk_split_2_21,input_chunk_split_2_22,input_chunk_split_2_23,input_chunk_split_2_24,input_chunk_split_2_25,input_chunk_split_2_26,input_chunk_split_2_27,input_chunk_split_2_28,input_chunk_split_2_29,input_chunk_split_2_30,input_chunk_split_2_31,input_chunk_split_2_32,input_chunk_split_2_33,input_chunk_split_2_34,input_chunk_split_2_35,input_chunk_split_2_36,input_chunk_split_2_37,input_chunk_split_2_38,input_chunk_split_2_39,input_chunk_split_2_40,input_chunk_split_2_41,input_chunk_split_2_42,input_chunk_split_2_43,input_chunk_split_2_44,input_chunk_split_2_45,input_chunk_split_2_46,input_chunk_split_2_47,input_chunk_split_2_48,input_chunk_split_2_49,input_chunk_split_2_50,input_chunk_split_2_51,input_chunk_split_2_52,input_chunk_split_2_53,input_chunk_split_2_54,input_chunk_split_2_55,input_chunk_split_2_56,input_chunk_split_2_57,input_chunk_split_2_58,input_chunk_split_2_59,input_chunk_split_2_60,input_chunk_split_2_61,input_chunk_split_2_62,input_chunk_split_2_63,input_chunk_split_2_64,input_chunk_split_2_65,input_chunk_split_2_66,input_chunk_split_2_67,input_chunk_split_2_68,input_chunk_split_2_69,input_chunk_split_2_70,input_chunk_split_2_71,List.append_assoc]

#check input_split_2

theorem prefix_coverage_2 :
    (boundedViews 2).all (prefixCovered prefixGroups_2 2) = true := by
  rw [input_split_2]
  simp only [List.all_append,prefix_check_2_0,prefix_check_2_1,prefix_check_2_2,prefix_check_2_3,prefix_check_2_4,prefix_check_2_5,prefix_check_2_6,prefix_check_2_7,prefix_check_2_8,prefix_check_2_9,prefix_check_2_10,prefix_check_2_11,prefix_check_2_12,prefix_check_2_13,prefix_check_2_14,prefix_check_2_15,prefix_check_2_16,prefix_check_2_17,prefix_check_2_18,prefix_check_2_19,prefix_check_2_20,prefix_check_2_21,prefix_check_2_22,prefix_check_2_23,prefix_check_2_24,prefix_check_2_25,prefix_check_2_26,prefix_check_2_27,prefix_check_2_28,prefix_check_2_29,prefix_check_2_30,prefix_check_2_31,prefix_check_2_32,prefix_check_2_33,prefix_check_2_34,prefix_check_2_35,prefix_check_2_36,prefix_check_2_37,prefix_check_2_38,prefix_check_2_39,prefix_check_2_40,prefix_check_2_41,prefix_check_2_42,prefix_check_2_43,prefix_check_2_44,prefix_check_2_45,prefix_check_2_46,prefix_check_2_47,prefix_check_2_48,prefix_check_2_49,prefix_check_2_50,prefix_check_2_51,prefix_check_2_52,prefix_check_2_53,prefix_check_2_54,prefix_check_2_55,prefix_check_2_56,prefix_check_2_57,prefix_check_2_58,prefix_check_2_59,prefix_check_2_60,prefix_check_2_61,prefix_check_2_62,prefix_check_2_63,prefix_check_2_64,prefix_check_2_65,prefix_check_2_66,prefix_check_2_67,prefix_check_2_68,prefix_check_2_69,prefix_check_2_70,prefix_check_2_71,Bool.and_true,Bool.true_and]

#check prefix_coverage_2
#print axioms prefix_coverage_2

end Fusion196.VerticalStack.PrebadgeMacroCorrelation
