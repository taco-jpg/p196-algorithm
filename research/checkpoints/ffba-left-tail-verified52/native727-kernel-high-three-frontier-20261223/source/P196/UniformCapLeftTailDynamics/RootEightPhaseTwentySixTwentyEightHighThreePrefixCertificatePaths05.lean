import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateAllowed01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths04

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

theorem hi3_path_445 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,11,15,15]) (hi3_empty_817 [])
  · exact hi3_path_444

#print axioms hi3_path_445

theorem hi3_path_446 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,0,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_441
  · exact hi3_path_445

#print axioms hi3_path_446

theorem hi3_path_447 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 0 2
      (hi3_outer_pred 1 [5,11,15,0]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,0]) hi3_step_383 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_434
  · exact hi3_path_446

#print axioms hi3_path_447

theorem hi3_path_450 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,15,0,16,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,0,16,1,1,9]) (hi3_excluded_106 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,0,16,1,1,14]) (hi3_excluded_105 (highThreePredecessorRows 1))

#print axioms hi3_path_450

theorem hi3_path_451 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_450
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_451

theorem hi3_path_454 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,0,16,1,6,9]) (hi3_excluded_107 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,0,16,1,6,9]) (hi3_excluded_107 (highThreePredecessorRows 1))

#print axioms hi3_path_454

theorem hi3_path_455 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,0,16,1,6]) (hi3_empty_819 [])
  · exact hi3_path_454

#print axioms hi3_path_455

theorem hi3_path_456 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,0,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,0,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_451
  · exact hi3_path_455

#print axioms hi3_path_456

theorem hi3_path_458 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,15,0,16,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,0,16,5,11,14]) (hi3_excluded_108 (highThreePredecessorRows 1))

#print axioms hi3_path_458

theorem hi3_path_461 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,0,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,16,5,11,18]) (hi3_excluded_109 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,16,5,11,18]) (hi3_excluded_109 (highThreePredecessorRows 1))

#print axioms hi3_path_461

theorem hi3_path_462 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_458
  · exact hi3_path_461

#print axioms hi3_path_462

theorem hi3_path_465 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,0,16,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,16,5,16,8]) (hi3_excluded_110 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,16,5,16,8]) (hi3_excluded_110 (highThreePredecessorRows 1))

#print axioms hi3_path_465

theorem hi3_path_466 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,0,16,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,0,16,5,16]) (hi3_empty_820 [])
  · exact hi3_path_465

#print axioms hi3_path_466

theorem hi3_path_467 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,0,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,15,0,16]) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_462
  · exact hi3_path_466

#print axioms hi3_path_467

theorem hi3_path_468 :
    PrefixPortCover [5,6,6,12] [] 0 0 1 1 3
      (hi3_outer_pred 1 [5,11,15,0]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 0 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,0]) hi3_step_398 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_456
  · exact hi3_path_467

#print axioms hi3_path_468

theorem hi3_path_469 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 1 [5,11,15]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 0 0 1
    [(0,1,0),(0,1,1)] (hi3_outer_pred 1 [5,11,15]) hi3_step_445 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_447
  · exact hi3_path_468

#print axioms hi3_path_469

theorem hi3_path_472 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,15,5,1,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,4]) (hi3_excluded_111 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,9]) (hi3_excluded_113 (highThreePredecessorRows 1))

#print axioms hi3_path_472

theorem hi3_path_475 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,8]) (hi3_excluded_112 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,11,8]) (hi3_excluded_112 (highThreePredecessorRows 1))

#print axioms hi3_path_475

theorem hi3_path_476 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_472
  · exact hi3_path_475

#print axioms hi3_path_476

theorem hi3_path_479 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,5,1,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,1,11,15,18]) (hi3_excluded_114 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,1,11,15,18]) (hi3_excluded_114 (highThreePredecessorRows 1))

#print axioms hi3_path_479

theorem hi3_path_480 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,15,5,1,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,5,1,11,15]) (hi3_empty_817 [])
  · exact hi3_path_479

#print axioms hi3_path_480

theorem hi3_path_481 :
    PrefixPortCover [6,6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,5,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_476
  · exact hi3_path_480

#print axioms hi3_path_481

theorem hi3_path_483 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,5,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,15,5,1,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,5,1,16,1,4]) (hi3_excluded_115 (highThreePredecessorRows 1))

#print axioms hi3_path_483

theorem hi3_path_486 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,5,1,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,5,1,16,1,9]) (hi3_excluded_116 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,5,1,16,1,9]) (hi3_excluded_116 (highThreePredecessorRows 1))

#print axioms hi3_path_486

theorem hi3_path_487 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,1,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,5,1,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_483
  · exact hi3_path_486

#print axioms hi3_path_487

theorem hi3_path_488 :
    PrefixPortCover [6,6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,5,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_487
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,1,16]) (hi3_empty_821 [])

#print axioms hi3_path_488

theorem hi3_path_489 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 0 1
      (hi3_outer_pred 1 [5,11,15,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 0 1
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5]) hi3_step_413 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_481
  · exact hi3_path_488

#print axioms hi3_path_489

theorem hi3_path_491 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,15,5,6,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,5,6,1,11,14]) (hi3_excluded_117 (highThreePredecessorRows 1))

#print axioms hi3_path_491

theorem hi3_path_494 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,6,1,11,18]) (hi3_excluded_118 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,6,1,11,18]) (hi3_excluded_118 (highThreePredecessorRows 1))

#print axioms hi3_path_494

theorem hi3_path_495 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_491
  · exact hi3_path_494

#print axioms hi3_path_495

theorem hi3_path_498 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,5,6,1,16,8]) (hi3_excluded_119 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,5,6,1,16,8]) (hi3_excluded_119 (highThreePredecessorRows 1))

#print axioms hi3_path_498

theorem hi3_path_499 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6,1,16]) (hi3_empty_820 [])
  · exact hi3_path_498

#print axioms hi3_path_499

theorem hi3_path_500 :
    PrefixPortCover [6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_495
  · exact hi3_path_499

#print axioms hi3_path_500

theorem hi3_path_503 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,5,6,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,15,5,6,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,5,6,6,1,9]) (hi3_excluded_121 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,5,6,6,1,14]) (hi3_excluded_120 (highThreePredecessorRows 1))

#print axioms hi3_path_503

theorem hi3_path_504 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,15,5,6,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_503
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,15,5,6,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_504

theorem hi3_path_507 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,5,6,6,6,9]) hi3_allowed_143
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,5,6,6,6,9]) hi3_allowed_143

#print axioms hi3_path_507

theorem hi3_path_508 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5,6,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,15,5,6,6,6]) (hi3_empty_819 [])
  · exact hi3_path_507

#print axioms hi3_path_508

theorem hi3_path_509 :
    PrefixPortCover [6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,15,5,6]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_504
  · exact hi3_path_508

#print axioms hi3_path_509

theorem hi3_path_510 :
    PrefixPortCover [5,6,6,12] [] 0 1 0 1 2
      (hi3_outer_pred 1 [5,11,15,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 0 1 2
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,15,5]) hi3_step_416 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_500
  · exact hi3_path_509

#print axioms hi3_path_510

theorem hi3_path_511 :
    PrefixPortCover [4,5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 1 [5,11,15]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 1 0 1 2
    [(5,0,0),(5,0,1)] (hi3_outer_pred 1 [5,11,15]) hi3_step_446 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_489
  · exact hi3_path_510

#print axioms hi3_path_511

theorem hi3_path_512 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 0 1 1 4
    [(15,0,0),(15,0,1)] (hi3_outer_pred 1 [5,11]) hi3_step_444 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_469
  · exact hi3_path_511

#print axioms hi3_path_512

theorem hi3_path_513 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5]) := by
  refine prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_427
  · exact hi3_path_512

#print axioms hi3_path_513

theorem hi3_path_515 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,16,0,11,1,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,11,1,1,11,14]) (hi3_excluded_122 (highThreePredecessorRows 1))

#print axioms hi3_path_515

theorem hi3_path_518 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,1,1,11,18]) (hi3_excluded_123 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,1,1,11,18]) (hi3_excluded_123 (highThreePredecessorRows 1))

#print axioms hi3_path_518

theorem hi3_path_519 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_515
  · exact hi3_path_518

#print axioms hi3_path_519

theorem hi3_path_522 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,1,1,16,8]) (hi3_excluded_124 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,1,1,16,8]) (hi3_excluded_124 (highThreePredecessorRows 1))

#print axioms hi3_path_522

theorem hi3_path_523 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,1,1,16]) (hi3_empty_820 [])
  · exact hi3_path_522

#print axioms hi3_path_523

theorem hi3_path_524 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_519
  · exact hi3_path_523

#print axioms hi3_path_524

theorem hi3_path_527 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,1,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,16,0,11,1,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,11,1,6,1,9]) (hi3_excluded_126 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,11,1,6,1,14]) (hi3_excluded_125 (highThreePredecessorRows 1))

#print axioms hi3_path_527

theorem hi3_path_528 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,16,0,11,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_527
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,1,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_528

theorem hi3_path_531 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,0,11,1,6,6,9]) (hi3_excluded_127 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,0,11,1,6,6,9]) (hi3_excluded_127 (highThreePredecessorRows 1))

#print axioms hi3_path_531

theorem hi3_path_532 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,11,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,1,6,6]) (hi3_empty_819 [])
  · exact hi3_path_531

#print axioms hi3_path_532

theorem hi3_path_533 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,16,0,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_528
  · exact hi3_path_532

#print axioms hi3_path_533

theorem hi3_path_534 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 0 2
      (hi3_outer_pred 1 [5,16,0,11]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,11]) hi3_step_435 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_524
  · exact hi3_path_533

#print axioms hi3_path_534

theorem hi3_path_537 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,16,0,11,5,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,4]) (hi3_excluded_128 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,9]) (hi3_excluded_130 (highThreePredecessorRows 1))

#print axioms hi3_path_537

theorem hi3_path_540 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,8]) (hi3_excluded_129 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,11,8]) (hi3_excluded_129 (highThreePredecessorRows 1))

#print axioms hi3_path_540

theorem hi3_path_541 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_537
  · exact hi3_path_540

#print axioms hi3_path_541

theorem hi3_path_544 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,11,5,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,16,0,11,5,11,15,18]) (hi3_excluded_131 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,16,0,11,5,11,15,18]) (hi3_excluded_131 (highThreePredecessorRows 1))

#print axioms hi3_path_544

theorem hi3_path_545 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,16,0,11,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,11,5,11,15]) (hi3_empty_817 [])
  · exact hi3_path_544

#print axioms hi3_path_545

theorem hi3_path_546 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,16,0,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,16,0,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_541
  · exact hi3_path_545

#print axioms hi3_path_546

theorem hi3_path_548 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,16,0,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,16,0,11,5,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,16,0,11,5,16,1,4]) (hi3_excluded_132 (highThreePredecessorRows 1))

#print axioms hi3_path_548

theorem hi3_path_551 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,16,0,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,16,0,11,5,16,1,9]) (hi3_excluded_133 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,16,0,11,5,16,1,9]) (hi3_excluded_133 (highThreePredecessorRows 1))

#print axioms hi3_path_551

theorem hi3_path_552 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,16,0,11,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,16,0,11,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_548
  · exact hi3_path_551

#print axioms hi3_path_552

theorem hi3_path_553 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,16,0,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,16,0,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_552
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,16,0,11,5,16]) (hi3_empty_821 [])

#print axioms hi3_path_553

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
