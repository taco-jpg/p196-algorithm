import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty08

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

theorem hi3_empty_512 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_163 ([]++tail)
  · exact hi3_empty_164 ([]++tail)

#print axioms hi3_empty_512

theorem hi3_empty_513 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_511 ([]++tail)
  · exact hi3_empty_512 ([]++tail)

#print axioms hi3_empty_513

theorem hi3_empty_514 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_510 ([]++tail)
  · exact hi3_empty_513 ([]++tail)

#print axioms hi3_empty_514

theorem hi3_empty_515 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_172 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_152 ([]++tail)
  · exact hi3_empty_153 ([]++tail)

#print axioms hi3_empty_515

theorem hi3_empty_516 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_155 ([]++tail)
  · exact hi3_empty_156 ([]++tail)

#print axioms hi3_empty_516

theorem hi3_empty_517 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_515 ([]++tail)
  · exact hi3_empty_516 ([]++tail)

#print axioms hi3_empty_517

theorem hi3_empty_518 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_145 ([]++tail)
  · exact hi3_empty_146 ([]++tail)

#print axioms hi3_empty_518

theorem hi3_empty_519 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_148 ([]++tail)
  · exact hi3_empty_149 ([]++tail)

#print axioms hi3_empty_519

theorem hi3_empty_520 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_518 ([]++tail)
  · exact hi3_empty_519 ([]++tail)

#print axioms hi3_empty_520

theorem hi3_empty_521 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_517 ([]++tail)
  · exact hi3_empty_520 ([]++tail)

#print axioms hi3_empty_521

theorem hi3_empty_522 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_514 ([]++tail)
  · exact hi3_empty_521 ([]++tail)

#print axioms hi3_empty_522

theorem hi3_empty_523 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_507 ([]++tail)
  · exact hi3_empty_522 ([]++tail)

#print axioms hi3_empty_523

theorem hi3_empty_524 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 0 0
    [] (fun _ => False) hi3_step_286 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_524

theorem hi3_empty_525 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 1 1
    [] (fun _ => False) hi3_step_287 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_525

theorem hi3_empty_526 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 0 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_288 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_524 ([]++tail)
  · exact hi3_empty_525 ([]++tail)

#print axioms hi3_empty_526

theorem hi3_empty_527 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 1 6
    [] (fun _ => False) hi3_step_289 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_527

theorem hi3_empty_528 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 0 0 6
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_245 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_526 ([]++tail)
  · exact hi3_empty_527 ([11]++tail)

#print axioms hi3_empty_528

theorem hi3_empty_529 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 1 0 4
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_290 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_529

theorem hi3_empty_530 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 1 0
    [] (fun _ => False) hi3_step_291 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_530

theorem hi3_empty_531 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 1 1 0
    [] (fun _ => False) hi3_step_292 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_531

theorem hi3_empty_532 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 1 1 5
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_293 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_530 ([]++tail)
  · exact hi3_empty_531 ([]++tail)

#print axioms hi3_empty_532

theorem hi3_empty_533 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 0 1 7
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_248 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_529 ([]++tail)
  · exact hi3_empty_532 ([]++tail)

#print axioms hi3_empty_533

theorem hi3_empty_534 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_528 ([]++tail)
  · exact hi3_empty_533 ([]++tail)

#print axioms hi3_empty_534

theorem hi3_empty_535 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_294 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_535

theorem hi3_empty_536 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 1 6
    [] (fun _ => False) hi3_step_295 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_536

theorem hi3_empty_537 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_535 ([]++tail)
  · exact hi3_empty_536 ([]++tail)

#print axioms hi3_empty_537

theorem hi3_empty_538 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 0 4
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_296 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_357 ([]++tail)
  · exact hi3_empty_358 ([]++tail)

#print axioms hi3_empty_538

theorem hi3_empty_539 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 1 5
    [(14,0,1)] (fun _ => False) hi3_step_297 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_364 ([]++tail)

#print axioms hi3_empty_539

theorem hi3_empty_540 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_538 ([]++tail)
  · exact hi3_empty_539 ([]++tail)

#print axioms hi3_empty_540

theorem hi3_empty_541 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_537 ([11]++tail)
  · exact hi3_empty_540 ([]++tail)

#print axioms hi3_empty_541

theorem hi3_empty_542 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_534 ([]++tail)
  · exact hi3_empty_541 ([]++tail)

#print axioms hi3_empty_542

theorem hi3_empty_543 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 0 1 0 5
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_298 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_0 ([]++tail)
  · exact hi3_empty_1 ([]++tail)

#print axioms hi3_empty_543

theorem hi3_empty_544 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_299 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_544

theorem hi3_empty_545 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_258 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_543 ([]++tail)
  · exact hi3_empty_544 ([11]++tail)

#print axioms hi3_empty_545

theorem hi3_empty_546 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_300 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_524 ([]++tail)
  · exact hi3_empty_525 ([]++tail)

#print axioms hi3_empty_546

theorem hi3_empty_547 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 0 1 0 1 5
    [(4,1,1)] (fun _ => False) hi3_step_301 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_530 ([]++tail)

#print axioms hi3_empty_547

theorem hi3_empty_548 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_261 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_546 ([]++tail)
  · exact hi3_empty_547 ([]++tail)

#print axioms hi3_empty_548

theorem hi3_empty_549 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_545 ([]++tail)
  · exact hi3_empty_548 ([]++tail)

#print axioms hi3_empty_549

theorem hi3_empty_550 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_550

theorem hi3_empty_551 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_551

theorem hi3_empty_552 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_550 ([]++tail)
  · exact hi3_empty_551 ([]++tail)

#print axioms hi3_empty_552

theorem hi3_empty_553 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_549 ([]++tail)
  · exact hi3_empty_552 ([]++tail)

#print axioms hi3_empty_553

theorem hi3_empty_554 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_542 ([]++tail)
  · exact hi3_empty_553 ([]++tail)

#print axioms hi3_empty_554

theorem hi3_empty_555 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 0 1 0 6
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_265 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_535 ([]++tail)
  · exact hi3_empty_536 ([]++tail)

#print axioms hi3_empty_555

theorem hi3_empty_556 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 0 1 1 7
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_266 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_538 ([]++tail)
  · exact hi3_empty_539 ([]++tail)

#print axioms hi3_empty_556

theorem hi3_empty_557 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_555 ([11]++tail)
  · exact hi3_empty_556 ([]++tail)

#print axioms hi3_empty_557

theorem hi3_empty_558 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_268 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_526 ([]++tail)
  · exact hi3_empty_527 ([11]++tail)

#print axioms hi3_empty_558

theorem hi3_empty_559 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 1 1 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_269 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_529 ([]++tail)
  · exact hi3_empty_532 ([]++tail)

#print axioms hi3_empty_559

theorem hi3_empty_560 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_558 ([]++tail)
  · exact hi3_empty_559 ([]++tail)

#print axioms hi3_empty_560

theorem hi3_empty_561 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_557 ([]++tail)
  · exact hi3_empty_560 ([]++tail)

#print axioms hi3_empty_561

theorem hi3_empty_562 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_272 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_562

theorem hi3_empty_563 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_273 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_563

theorem hi3_empty_564 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_562 ([]++tail)
  · exact hi3_empty_563 ([]++tail)

#print axioms hi3_empty_564

theorem hi3_empty_565 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_543 ([]++tail)
  · exact hi3_empty_544 ([11]++tail)

#print axioms hi3_empty_565

theorem hi3_empty_566 (tail : List Nat) :
    PrefixPortCover ([11,5,11]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_546 ([]++tail)
  · exact hi3_empty_547 ([]++tail)

#print axioms hi3_empty_566

theorem hi3_empty_567 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_565 ([]++tail)
  · exact hi3_empty_566 ([]++tail)

#print axioms hi3_empty_567

theorem hi3_empty_568 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_564 ([]++tail)
  · exact hi3_empty_567 ([]++tail)

#print axioms hi3_empty_568

theorem hi3_empty_569 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_561 ([]++tail)
  · exact hi3_empty_568 ([]++tail)

#print axioms hi3_empty_569

theorem hi3_empty_570 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_554 ([]++tail)
  · exact hi3_empty_569 ([]++tail)

#print axioms hi3_empty_570

theorem hi3_empty_571 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_198 ([]++tail)
  · exact hi3_empty_205 ([]++tail)

#print axioms hi3_empty_571

theorem hi3_empty_572 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,14]++tail)
  · exact hi3_empty_182 ([]++tail)

#print axioms hi3_empty_572

theorem hi3_empty_573 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,14]++tail)
  · exact hi3_empty_189 ([]++tail)

#print axioms hi3_empty_573

theorem hi3_empty_574 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_572 ([]++tail)
  · exact hi3_empty_573 ([]++tail)

#print axioms hi3_empty_574

theorem hi3_empty_575 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,14]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_571 ([]++tail)
  · exact hi3_empty_574 ([]++tail)

#print axioms hi3_empty_575

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
