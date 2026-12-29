import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths06

/-! Source-only partition of the existing d2dd6619 certificate.
Only declaration placement and required helper visibility change.
All original proof bodies, finite facts, and resource limits are literal. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightHighThreePrefixRows

theorem hi3_path_667 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,5,5,16,1,6,9]) (hi3_excluded_166 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,5,5,16,1,6,9]) (hi3_excluded_166 (highThreePredecessorRows 1))

#print axioms hi3_path_667

theorem hi3_path_668 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,5,5,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,5,16,1,6]) (hi3_empty_819 [])
  · exact hi3_path_667

#print axioms hi3_path_668

theorem hi3_path_669 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,5,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_664
  · exact hi3_path_668

#print axioms hi3_path_669

theorem hi3_path_671 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,5,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,5,5,16,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,5,5,16,5,11,14]) (hi3_excluded_167 (highThreePredecessorRows 1))

#print axioms hi3_path_671

theorem hi3_path_674 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,5,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,5,16,5,11,18]) (hi3_excluded_168 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,5,16,5,11,18]) (hi3_excluded_168 (highThreePredecessorRows 1))

#print axioms hi3_path_674

theorem hi3_path_675 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,5,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_671
  · exact hi3_path_674

#print axioms hi3_path_675

theorem hi3_path_678 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,5,5,16,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,5,5,16,5,16,8]) (hi3_excluded_169 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,5,5,16,5,16,8]) (hi3_excluded_169 (highThreePredecessorRows 1))

#print axioms hi3_path_678

theorem hi3_path_679 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,5,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,5,16,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,5,5,16,5,16]) (hi3_empty_820 [])
  · exact hi3_path_678

#print axioms hi3_path_679

theorem hi3_path_680 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,5,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,5,5,16]) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_675
  · exact hi3_path_679

#print axioms hi3_path_680

theorem hi3_path_681 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 1 [5,16,5,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 1 2
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,5,5]) hi3_step_432 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_669
  · exact hi3_path_680

#print axioms hi3_path_681

theorem hi3_path_682 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 1 [5,16,5]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,16,5]) hi3_step_452 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_660
  · exact hi3_path_681

#print axioms hi3_path_682

theorem hi3_path_683 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 1 0 1 3
    [(5,0,0),(5,0,1)] (hi3_outer_pred 1 [5,16]) hi3_step_450 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_640
  · exact hi3_path_682

#print axioms hi3_path_683

theorem hi3_path_684 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5]) := by
  refine prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_598
  · exact hi3_path_683

#print axioms hi3_path_684

theorem hi3_path_685 :
    PrefixPortCover [10,6,5,4,5,6,6,12] [] 1 0 0 1 8
      (hi3_outer_pred 1 []) := by
  refine prefix_cons_cover_of_edges 10 [6,5,4,5,6,6,12] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 []) hi3_step_440 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_513
  · exact hi3_path_684

#print axioms hi3_path_685

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
