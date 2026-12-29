import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07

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

theorem hi3_empty_448 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 0 0
    [] (fun _ => False) hi3_step_237 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_448

theorem hi3_empty_449 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 1 1
    [] (fun _ => False) hi3_step_238 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_449

theorem hi3_empty_450 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 0 0 1 5
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_218 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_448 ([]++tail)
  · exact hi3_empty_449 ([]++tail)

#print axioms hi3_empty_450

theorem hi3_empty_451 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_447 ([]++tail)
  · exact hi3_empty_450 ([]++tail)

#print axioms hi3_empty_451

theorem hi3_empty_452 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_239 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_452

theorem hi3_empty_453 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_240 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_453

theorem hi3_empty_454 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_452 ([]++tail)
  · exact hi3_empty_453 ([]++tail)

#print axioms hi3_empty_454

theorem hi3_empty_455 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 0
    [] (fun _ => False) hi3_step_241 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_455

theorem hi3_empty_456 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 1 1
    [] (fun _ => False) hi3_step_242 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_456

theorem hi3_empty_457 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 1 1 1 4
    [(14,1,0),(14,1,1)] (fun _ => False) hi3_step_224 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_455 ([]++tail)
  · exact hi3_empty_456 ([]++tail)

#print axioms hi3_empty_457

theorem hi3_empty_458 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_454 ([]++tail)
  · exact hi3_empty_457 ([]++tail)

#print axioms hi3_empty_458

theorem hi3_empty_459 (tail : List Nat) :
    PrefixPortCover ([1,6,5,15]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,15]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_451 ([]++tail)
  · exact hi3_empty_458 ([]++tail)

#print axioms hi3_empty_459

theorem hi3_empty_460 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 5
    [] (fun _ => False) hi3_step_243 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_460

theorem hi3_empty_461 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 6
    [] (fun _ => False) hi3_step_244 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_461

theorem hi3_empty_462 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 0 6
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_245 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_460 ([]++tail)
  · exact hi3_empty_461 ([]++tail)

#print axioms hi3_empty_462

theorem hi3_empty_463 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 0 4
    [] (fun _ => False) hi3_step_246 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_463

theorem hi3_empty_464 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 5
    [] (fun _ => False) hi3_step_247 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_464

theorem hi3_empty_465 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 1 7
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_248 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_463 ([]++tail)
  · exact hi3_empty_464 ([]++tail)

#print axioms hi3_empty_465

theorem hi3_empty_466 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_462 ([]++tail)
  · exact hi3_empty_465 ([]++tail)

#print axioms hi3_empty_466

theorem hi3_empty_467 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_250 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_467

theorem hi3_empty_468 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 6
    [] (fun _ => False) hi3_step_251 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_468

theorem hi3_empty_469 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_467 ([]++tail)
  · exact hi3_empty_468 ([]++tail)

#print axioms hi3_empty_469

theorem hi3_empty_470 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 0 4
    [] (fun _ => False) hi3_step_252 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_470

theorem hi3_empty_471 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 5
    [] (fun _ => False) hi3_step_253 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_471

theorem hi3_empty_472 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_470 ([]++tail)
  · exact hi3_empty_471 ([]++tail)

#print axioms hi3_empty_472

theorem hi3_empty_473 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_469 ([]++tail)
  · exact hi3_empty_472 ([]++tail)

#print axioms hi3_empty_473

theorem hi3_empty_474 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_466 ([]++tail)
  · exact hi3_empty_473 ([]++tail)

#print axioms hi3_empty_474

theorem hi3_empty_475 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_256 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_475

theorem hi3_empty_476 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_257 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_476

theorem hi3_empty_477 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 6
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_258 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_475 ([]++tail)
  · exact hi3_empty_476 ([]++tail)

#print axioms hi3_empty_477

theorem hi3_empty_478 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 0 4
    [] (fun _ => False) hi3_step_259 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_478

theorem hi3_empty_479 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 5
    [] (fun _ => False) hi3_step_260 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_479

theorem hi3_empty_480 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 1 7
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_261 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_478 ([]++tail)
  · exact hi3_empty_479 ([]++tail)

#print axioms hi3_empty_480

theorem hi3_empty_481 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_477 ([]++tail)
  · exact hi3_empty_480 ([]++tail)

#print axioms hi3_empty_481

theorem hi3_empty_482 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_482

theorem hi3_empty_483 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_483

theorem hi3_empty_484 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_482 ([]++tail)
  · exact hi3_empty_483 ([]++tail)

#print axioms hi3_empty_484

theorem hi3_empty_485 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_481 ([]++tail)
  · exact hi3_empty_484 ([]++tail)

#print axioms hi3_empty_485

theorem hi3_empty_486 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_474 ([]++tail)
  · exact hi3_empty_485 ([]++tail)

#print axioms hi3_empty_486

theorem hi3_empty_487 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 6
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_265 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_467 ([]++tail)
  · exact hi3_empty_468 ([]++tail)

#print axioms hi3_empty_487

theorem hi3_empty_488 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 1 7
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_266 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_470 ([]++tail)
  · exact hi3_empty_471 ([]++tail)

#print axioms hi3_empty_488

theorem hi3_empty_489 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_267 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_487 ([]++tail)
  · exact hi3_empty_488 ([]++tail)

#print axioms hi3_empty_489

theorem hi3_empty_490 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_268 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_460 ([]++tail)
  · exact hi3_empty_461 ([]++tail)

#print axioms hi3_empty_490

theorem hi3_empty_491 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_269 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_463 ([]++tail)
  · exact hi3_empty_464 ([]++tail)

#print axioms hi3_empty_491

theorem hi3_empty_492 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_270 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_490 ([]++tail)
  · exact hi3_empty_491 ([]++tail)

#print axioms hi3_empty_492

theorem hi3_empty_493 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_271 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_489 ([]++tail)
  · exact hi3_empty_492 ([]++tail)

#print axioms hi3_empty_493

theorem hi3_empty_494 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 6
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_272 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_494

theorem hi3_empty_495 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 1 7
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_273 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_495

theorem hi3_empty_496 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 0 0 3
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_274 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_494 ([]++tail)
  · exact hi3_empty_495 ([]++tail)

#print axioms hi3_empty_496

theorem hi3_empty_497 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_475 ([]++tail)
  · exact hi3_empty_476 ([]++tail)

#print axioms hi3_empty_497

theorem hi3_empty_498 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_478 ([]++tail)
  · exact hi3_empty_479 ([]++tail)

#print axioms hi3_empty_498

theorem hi3_empty_499 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 0 1 4
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_275 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_497 ([]++tail)
  · exact hi3_empty_498 ([]++tail)

#print axioms hi3_empty_499

theorem hi3_empty_500 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_496 ([]++tail)
  · exact hi3_empty_499 ([]++tail)

#print axioms hi3_empty_500

theorem hi3_empty_501 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_493 ([]++tail)
  · exact hi3_empty_500 ([]++tail)

#print axioms hi3_empty_501

theorem hi3_empty_502 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,1]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,1]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_486 ([]++tail)
  · exact hi3_empty_501 ([]++tail)

#print axioms hi3_empty_502

theorem hi3_empty_503 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_166 ([]++tail)
  · exact hi3_empty_173 ([]++tail)

#print axioms hi3_empty_503

theorem hi3_empty_504 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_147 ([]++tail)
  · exact hi3_empty_150 ([]++tail)

#print axioms hi3_empty_504

theorem hi3_empty_505 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_154 ([]++tail)
  · exact hi3_empty_157 ([]++tail)

#print axioms hi3_empty_505

theorem hi3_empty_506 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_504 ([]++tail)
  · exact hi3_empty_505 ([]++tail)

#print axioms hi3_empty_506

theorem hi3_empty_507 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_503 ([]++tail)
  · exact hi3_empty_506 ([]++tail)

#print axioms hi3_empty_507

theorem hi3_empty_508 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_167 ([]++tail)
  · exact hi3_empty_168 ([]++tail)

#print axioms hi3_empty_508

theorem hi3_empty_509 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_170 ([]++tail)
  · exact hi3_empty_171 ([]++tail)

#print axioms hi3_empty_509

theorem hi3_empty_510 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_508 ([]++tail)
  · exact hi3_empty_509 ([]++tail)

#print axioms hi3_empty_510

theorem hi3_empty_511 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 0 4
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_164 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_160 ([]++tail)
  · exact hi3_empty_161 ([]++tail)

#print axioms hi3_empty_511

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
