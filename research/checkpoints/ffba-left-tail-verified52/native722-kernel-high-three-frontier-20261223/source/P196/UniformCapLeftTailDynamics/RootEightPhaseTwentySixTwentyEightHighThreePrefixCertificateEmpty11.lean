import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10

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

theorem hi3_empty_640 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 1 0 1 0 6
    [(14,0,0)] (fun _ => False) hi3_step_323 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_610 ([]++tail)

#print axioms hi3_empty_640

theorem hi3_empty_641 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 0 1 1 7
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_324 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_619 ([4]++tail)
  · exact hi3_empty_622 ([]++tail)

#print axioms hi3_empty_641

theorem hi3_empty_642 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_640 ([4]++tail)
  · exact hi3_empty_641 ([]++tail)

#print axioms hi3_empty_642

theorem hi3_empty_643 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_325 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_643

theorem hi3_empty_644 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 1 0 1 6
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_326 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_612 ([4]++tail)
  · exact hi3_empty_615 ([]++tail)

#print axioms hi3_empty_644

theorem hi3_empty_645 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_643 ([11,1,4]++tail)
  · exact hi3_empty_644 ([]++tail)

#print axioms hi3_empty_645

theorem hi3_empty_646 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_642 ([]++tail)
  · exact hi3_empty_645 ([]++tail)

#print axioms hi3_empty_646

theorem hi3_empty_647 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_327 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_30 ([]++tail)
  · exact hi3_empty_31 ([]++tail)

#print axioms hi3_empty_647

theorem hi3_empty_648 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 0 0 1 0 6
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_328 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_626 ([]++tail)
  · exact hi3_empty_647 ([]++tail)

#print axioms hi3_empty_648

theorem hi3_empty_649 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_329 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_649

theorem hi3_empty_650 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_648 ([]++tail)
  · exact hi3_empty_649 ([11,1]++tail)

#print axioms hi3_empty_650

theorem hi3_empty_651 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_330 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_651

theorem hi3_empty_652 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 0 1 0 1 6
    [(9,0,0),(9,0,1)] (fun _ => False) hi3_step_331 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_628 ([4]++tail)
  · exact hi3_empty_632 ([]++tail)

#print axioms hi3_empty_652

theorem hi3_empty_653 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_651 ([11,1,4]++tail)
  · exact hi3_empty_652 ([]++tail)

#print axioms hi3_empty_653

theorem hi3_empty_654 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_650 ([4]++tail)
  · exact hi3_empty_653 ([]++tail)

#print axioms hi3_empty_654

theorem hi3_empty_655 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11,1,4]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11,1,4]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_646 ([]++tail)
  · exact hi3_empty_654 ([]++tail)

#print axioms hi3_empty_655

theorem hi3_empty_656 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,15,11,1,4]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,15,11,1,4]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_639 ([]++tail)
  · exact hi3_empty_655 ([]++tail)

#print axioms hi3_empty_656

theorem hi3_empty_657 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_237 ([]++tail)
  · exact hi3_empty_240 ([11]++tail)

#print axioms hi3_empty_657

theorem hi3_empty_658 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([11]++tail)
  · exact hi3_empty_228 ([]++tail)

#print axioms hi3_empty_658

theorem hi3_empty_659 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_230 ([]++tail)
  · exact hi3_empty_231 ([]++tail)

#print axioms hi3_empty_659

theorem hi3_empty_660 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_658 ([]++tail)
  · exact hi3_empty_659 ([11]++tail)

#print axioms hi3_empty_660

theorem hi3_empty_661 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_657 ([]++tail)
  · exact hi3_empty_660 ([]++tail)

#print axioms hi3_empty_661

theorem hi3_empty_662 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_332 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_662

theorem hi3_empty_663 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 0 0 1 1 6
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_188 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_235 ([]++tail)
  · exact hi3_empty_662 ([]++tail)

#print axioms hi3_empty_663

theorem hi3_empty_664 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_316 ([11]++tail)
  · exact hi3_empty_663 ([]++tail)

#print axioms hi3_empty_664

theorem hi3_empty_665 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_321 ([]++tail)
  · exact hi3_empty_322 ([]++tail)

#print axioms hi3_empty_665

theorem hi3_empty_666 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_664 ([]++tail)
  · exact hi3_empty_665 ([11]++tail)

#print axioms hi3_empty_666

theorem hi3_empty_667 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_227 ([]++tail)

#print axioms hi3_empty_667

theorem hi3_empty_668 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([11]++tail)
  · exact hi3_empty_667 ([]++tail)

#print axioms hi3_empty_668

theorem hi3_empty_669 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_330 ([]++tail)
  · exact hi3_empty_331 ([]++tail)

#print axioms hi3_empty_669

theorem hi3_empty_670 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_668 ([]++tail)
  · exact hi3_empty_669 ([11]++tail)

#print axioms hi3_empty_670

theorem hi3_empty_671 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_666 ([]++tail)
  · exact hi3_empty_670 ([]++tail)

#print axioms hi3_empty_671

theorem hi3_empty_672 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,15,11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,15,11]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_661 ([]++tail)
  · exact hi3_empty_671 ([]++tail)

#print axioms hi3_empty_672

theorem hi3_empty_673 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 0 4
    [] (fun _ => False) hi3_step_333 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_673

theorem hi3_empty_674 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 5
    [] (fun _ => False) hi3_step_334 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_674

theorem hi3_empty_675 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_673 ([]++tail)
  · exact hi3_empty_674 ([]++tail)

#print axioms hi3_empty_675

theorem hi3_empty_676 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 3
    [] (fun _ => False) hi3_step_335 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_676

theorem hi3_empty_677 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 4
    [] (fun _ => False) hi3_step_336 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_677

theorem hi3_empty_678 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_676 ([]++tail)
  · exact hi3_empty_677 ([]++tail)

#print axioms hi3_empty_678

theorem hi3_empty_679 (tail : List Nat) :
    PrefixPortCover ([11,10,15]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_675 ([]++tail)
  · exact hi3_empty_678 ([]++tail)

#print axioms hi3_empty_679

theorem hi3_empty_680 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 0 4
    [] (fun _ => False) hi3_step_337 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_680

theorem hi3_empty_681 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 1 5
    [] (fun _ => False) hi3_step_338 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_681

theorem hi3_empty_682 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_680 ([]++tail)
  · exact hi3_empty_681 ([]++tail)

#print axioms hi3_empty_682

theorem hi3_empty_683 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 3
    [] (fun _ => False) hi3_step_339 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_683

theorem hi3_empty_684 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 1 4
    [] (fun _ => False) hi3_step_340 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_684

theorem hi3_empty_685 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_683 ([]++tail)
  · exact hi3_empty_684 ([]++tail)

#print axioms hi3_empty_685

theorem hi3_empty_686 (tail : List Nat) :
    PrefixPortCover ([11,10,15]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_682 ([]++tail)
  · exact hi3_empty_685 ([]++tail)

#print axioms hi3_empty_686

theorem hi3_empty_687 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_679 ([]++tail)
  · exact hi3_empty_686 ([]++tail)

#print axioms hi3_empty_687

theorem hi3_empty_688 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,14]++tail)
  · exact hi3_empty_260 ([]++tail)

#print axioms hi3_empty_688

theorem hi3_empty_689 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,14]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_688 ([]++tail)
  · exact hi3_empty_232 ([1,1,11,14]++tail)

#print axioms hi3_empty_689

theorem hi3_empty_690 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,14]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,14]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_369 ([]++tail)

#print axioms hi3_empty_690

theorem hi3_empty_691 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,14]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,14]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([1,1,11,14]++tail)
  · exact hi3_empty_690 ([]++tail)

#print axioms hi3_empty_691

theorem hi3_empty_692 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_238 ([]++tail)
  · exact hi3_empty_239 ([]++tail)

#print axioms hi3_empty_692

theorem hi3_empty_693 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,14]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,14]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_691 ([]++tail)
  · exact hi3_empty_692 ([1,1,11,14]++tail)

#print axioms hi3_empty_693

theorem hi3_empty_694 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,1,1,11,14]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_689 ([]++tail)
  · exact hi3_empty_693 ([]++tail)

#print axioms hi3_empty_694

theorem hi3_empty_695 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,18]++tail)
  · exact hi3_empty_268 ([]++tail)

#print axioms hi3_empty_695

theorem hi3_empty_696 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_695 ([]++tail)
  · exact hi3_empty_232 ([1,1,11,18]++tail)

#print axioms hi3_empty_696

theorem hi3_empty_697 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,18]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_384 ([]++tail)

#print axioms hi3_empty_697

theorem hi3_empty_698 (tail : List Nat) :
    PrefixPortCover ([10,15,1,1,11,18]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,1,11,18]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([1,1,11,18]++tail)
  · exact hi3_empty_697 ([]++tail)

#print axioms hi3_empty_698

theorem hi3_empty_699 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,1,11,18]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,1,11,18]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_698 ([]++tail)
  · exact hi3_empty_692 ([1,1,11,18]++tail)

#print axioms hi3_empty_699

theorem hi3_empty_700 (tail : List Nat) :
    PrefixPortCover ([5,11,10,15,1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,15,1,1,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_696 ([]++tail)
  · exact hi3_empty_699 ([]++tail)

#print axioms hi3_empty_700

theorem hi3_empty_701 (tail : List Nat) :
    PrefixPortCover ([10,15,1,6,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,1,6,1]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,6,1]++tail)
  · exact hi3_empty_276 ([]++tail)

#print axioms hi3_empty_701

theorem hi3_empty_702 (tail : List Nat) :
    PrefixPortCover ([11,10,15,1,6,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15,1,6,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_701 ([]++tail)
  · exact hi3_empty_232 ([1,6,1]++tail)

#print axioms hi3_empty_702

theorem hi3_empty_703 (tail : List Nat) :
    PrefixPortCover ([15,1,6,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,6,1]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_392 ([]++tail)

#print axioms hi3_empty_703

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
