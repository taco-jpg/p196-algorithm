import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty11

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

theorem hi3_empty_704 (tail : List Nat) :
    PrefixPortCover ([10,15,1,6,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,6,1]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([1,6,1]++tail)
  · exact hi3_empty_703 ([]++tail)

#print axioms hi3_empty_704

theorem hi3_empty_705 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,6,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,6,1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_704 ([]++tail)
  · exact hi3_empty_692 ([1,6,1]++tail)

#print axioms hi3_empty_705

theorem hi3_empty_706 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,1,6,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_702 ([]++tail)
  · exact hi3_empty_705 ([]++tail)

#print axioms hi3_empty_706

theorem hi3_empty_707 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,11,4]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,11,4]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,11,4]++tail)
  · exact hi3_empty_312 ([]++tail)

#print axioms hi3_empty_707

theorem hi3_empty_708 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,11,4]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,11,4]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_707 ([]++tail)
  · exact hi3_empty_232 ([5,11,11,4]++tail)

#print axioms hi3_empty_708

theorem hi3_empty_709 (tail : List Nat) :
    PrefixPortCover ([15,5,11,11,4]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,11,4]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_406 ([]++tail)

#print axioms hi3_empty_709

theorem hi3_empty_710 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,11,4]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,11,4]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([5,11,11,4]++tail)
  · exact hi3_empty_709 ([]++tail)

#print axioms hi3_empty_710

theorem hi3_empty_711 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,11,4]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,11,4]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_710 ([]++tail)
  · exact hi3_empty_692 ([5,11,11,4]++tail)

#print axioms hi3_empty_711

theorem hi3_empty_712 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,5,11,11,4]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_708 ([]++tail)
  · exact hi3_empty_711 ([]++tail)

#print axioms hi3_empty_712

theorem hi3_empty_713 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,15,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,15,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,15,18]++tail)
  · exact hi3_empty_334 ([]++tail)

#print axioms hi3_empty_713

theorem hi3_empty_714 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,15,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,15,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_713 ([]++tail)
  · exact hi3_empty_232 ([5,11,15,18]++tail)

#print axioms hi3_empty_714

theorem hi3_empty_715 (tail : List Nat) :
    PrefixPortCover ([15,5,11,15,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,15,18]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_418 ([]++tail)

#print axioms hi3_empty_715

theorem hi3_empty_716 (tail : List Nat) :
    PrefixPortCover ([10,15,5,11,15,18]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,11,15,18]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([5,11,15,18]++tail)
  · exact hi3_empty_715 ([]++tail)

#print axioms hi3_empty_716

theorem hi3_empty_717 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,11,15,18]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,11,15,18]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_716 ([]++tail)
  · exact hi3_empty_692 ([5,11,15,18]++tail)

#print axioms hi3_empty_717

theorem hi3_empty_718 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,5,11,15,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_714 ([]++tail)
  · exact hi3_empty_717 ([]++tail)

#print axioms hi3_empty_718

theorem hi3_empty_719 (tail : List Nat) :
    PrefixPortCover ([10,15,5,16]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,16]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,16]++tail)
  · exact hi3_empty_346 ([]++tail)

#print axioms hi3_empty_719

theorem hi3_empty_720 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,16]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_719 ([]++tail)
  · exact hi3_empty_232 ([5,16]++tail)

#print axioms hi3_empty_720

theorem hi3_empty_721 (tail : List Nat) :
    PrefixPortCover ([15,5,16]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,16]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_428 ([]++tail)

#print axioms hi3_empty_721

theorem hi3_empty_722 (tail : List Nat) :
    PrefixPortCover ([10,15,5,16]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,5,16]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([5,16]++tail)
  · exact hi3_empty_721 ([]++tail)

#print axioms hi3_empty_722

theorem hi3_empty_723 (tail : List Nat) :
    PrefixPortCover ([11,10,15,5,16]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,5,16]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_722 ([]++tail)
  · exact hi3_empty_692 ([5,16]++tail)

#print axioms hi3_empty_723

theorem hi3_empty_724 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,5,16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_720 ([]++tail)
  · exact hi3_empty_723 ([]++tail)

#print axioms hi3_empty_724

theorem hi3_empty_725 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 0 0 0 9
    [] (fun _ => False) hi3_step_341 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_725

theorem hi3_empty_726 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 0 9
    [] (fun _ => False) hi3_step_342 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_726

theorem hi3_empty_727 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_725 ([]++tail)
  · exact hi3_empty_726 ([]++tail)

#print axioms hi3_empty_727

theorem hi3_empty_728 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 1 1 0 8
    [] (fun _ => False) hi3_step_343 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_728

theorem hi3_empty_729 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 0 1 1 1 9
    [] (fun _ => False) hi3_step_344 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_729

theorem hi3_empty_730 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_728 ([]++tail)
  · exact hi3_empty_729 ([]++tail)

#print axioms hi3_empty_730

theorem hi3_empty_731 (tail : List Nat) :
    PrefixPortCover ([11,15,0]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_727 ([]++tail)
  · exact hi3_empty_730 ([]++tail)

#print axioms hi3_empty_731

theorem hi3_empty_732 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 1 1 0 8
    [] (fun _ => False) hi3_step_345 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_732

theorem hi3_empty_733 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 1 1 1 9
    [] (fun _ => False) hi3_step_346 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_733

theorem hi3_empty_734 (tail : List Nat) :
    PrefixPortCover ([15,0]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_732 ([]++tail)
  · exact hi3_empty_733 ([]++tail)

#print axioms hi3_empty_734

theorem hi3_empty_735 (tail : List Nat) :
    PrefixPortCover ([11,15,0]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_618 ([0]++tail)
  · exact hi3_empty_734 ([]++tail)

#print axioms hi3_empty_735

theorem hi3_empty_736 (tail : List Nat) :
    PrefixPortCover ([5,11,15,0]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,0]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_731 ([]++tail)
  · exact hi3_empty_735 ([]++tail)

#print axioms hi3_empty_736

theorem hi3_empty_737 (tail : List Nat) :
    PrefixPortCover ([0,11]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([11]++tail) [] 1 0 0 1 0
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_347 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_372 ([]++tail)
  · exact hi3_empty_373 ([]++tail)

#print axioms hi3_empty_737

theorem hi3_empty_738 (tail : List Nat) :
    PrefixPortCover ([15,0,11]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0,11]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_737 ([]++tail)

#print axioms hi3_empty_738

theorem hi3_empty_739 (tail : List Nat) :
    PrefixPortCover ([11,15,0,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([0,11]++tail)
  · exact hi3_empty_738 ([]++tail)

#print axioms hi3_empty_739

theorem hi3_empty_740 (tail : List Nat) :
    PrefixPortCover ([5,11,15,0,11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,0,11]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_739 ([]++tail)
  · exact hi3_empty_332 ([0,11]++tail)

#print axioms hi3_empty_740

theorem hi3_empty_741 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 0 0
    [] (fun _ => False) hi3_step_348 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_741

theorem hi3_empty_742 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 1 1
    [] (fun _ => False) hi3_step_349 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_742

theorem hi3_empty_743 (tail : List Nat) :
    PrefixPortCover ([0,16]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([16]++tail) [] 1 0 0 1 0
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_347 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_741 ([]++tail)
  · exact hi3_empty_742 ([]++tail)

#print axioms hi3_empty_743

theorem hi3_empty_744 (tail : List Nat) :
    PrefixPortCover ([15,0,16]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([0,16]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_743 ([]++tail)

#print axioms hi3_empty_744

theorem hi3_empty_745 (tail : List Nat) :
    PrefixPortCover ([11,15,0,16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,0,16]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([0,16]++tail)
  · exact hi3_empty_744 ([]++tail)

#print axioms hi3_empty_745

theorem hi3_empty_746 (tail : List Nat) :
    PrefixPortCover ([5,11,15,0,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,0,16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_745 ([]++tail)
  · exact hi3_empty_332 ([0,16]++tail)

#print axioms hi3_empty_746

theorem hi3_empty_747 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 0 9
    [] (fun _ => False) hi3_step_350 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_747

theorem hi3_empty_748 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 9
    [] (fun _ => False) hi3_step_351 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_748

theorem hi3_empty_749 (tail : List Nat) :
    PrefixPortCover ([15,5]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_747 ([]++tail)
  · exact hi3_empty_748 ([]++tail)

#print axioms hi3_empty_749

theorem hi3_empty_750 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 1 0 8
    [] (fun _ => False) hi3_step_352 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_750

theorem hi3_empty_751 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 1 1 9
    [] (fun _ => False) hi3_step_353 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_751

theorem hi3_empty_752 (tail : List Nat) :
    PrefixPortCover ([15,5]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_750 ([]++tail)
  · exact hi3_empty_751 ([]++tail)

#print axioms hi3_empty_752

theorem hi3_empty_753 (tail : List Nat) :
    PrefixPortCover ([11,15,5]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_749 ([]++tail)
  · exact hi3_empty_752 ([]++tail)

#print axioms hi3_empty_753

theorem hi3_empty_754 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 1 0 8
    [] (fun _ => False) hi3_step_354 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_754

theorem hi3_empty_755 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 1 1 9
    [] (fun _ => False) hi3_step_355 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_755

theorem hi3_empty_756 (tail : List Nat) :
    PrefixPortCover ([15,5]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_754 ([]++tail)
  · exact hi3_empty_755 ([]++tail)

#print axioms hi3_empty_756

theorem hi3_empty_757 (tail : List Nat) :
    PrefixPortCover ([11,15,5]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_618 ([5]++tail)
  · exact hi3_empty_756 ([]++tail)

#print axioms hi3_empty_757

theorem hi3_empty_758 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_753 ([]++tail)
  · exact hi3_empty_757 ([]++tail)

#print axioms hi3_empty_758

theorem hi3_empty_759 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_148 ([]++tail)
  · exact hi3_empty_149 ([]++tail)

#print axioms hi3_empty_759

theorem hi3_empty_760 (tail : List Nat) :
    PrefixPortCover ([15,5,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_759 ([]++tail)

#print axioms hi3_empty_760

theorem hi3_empty_761 (tail : List Nat) :
    PrefixPortCover ([11,15,5,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,1]++tail)
  · exact hi3_empty_760 ([]++tail)

#print axioms hi3_empty_761

theorem hi3_empty_762 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_761 ([]++tail)
  · exact hi3_empty_332 ([5,1]++tail)

#print axioms hi3_empty_762

theorem hi3_empty_763 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_356 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_763

theorem hi3_empty_764 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_357 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_764

theorem hi3_empty_765 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_358 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_765

theorem hi3_empty_766 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 0 1 1 2
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_359 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_764 ([]++tail)
  · exact hi3_empty_765 ([]++tail)

#print axioms hi3_empty_766

theorem hi3_empty_767 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_763 ([14]++tail)
  · exact hi3_empty_766 ([]++tail)

#print axioms hi3_empty_767

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
