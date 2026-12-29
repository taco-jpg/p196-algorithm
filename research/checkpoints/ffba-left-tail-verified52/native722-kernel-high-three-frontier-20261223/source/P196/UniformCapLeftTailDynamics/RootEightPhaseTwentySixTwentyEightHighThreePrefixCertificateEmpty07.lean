import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps09
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06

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

theorem hi3_empty_384 (tail : List Nat) :
    PrefixPortCover ([1,1,11,18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,18]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_89 ([]++tail)
  · exact hi3_empty_58 ([11,18]++tail)

#print axioms hi3_empty_384

theorem hi3_empty_385 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,18]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_384 ([]++tail)

#print axioms hi3_empty_385

theorem hi3_empty_386 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,18]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,18]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([1,1,11,18]++tail)
  · exact hi3_empty_385 ([]++tail)

#print axioms hi3_empty_386

theorem hi3_empty_387 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,18]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_386 ([]++tail)
  · exact hi3_empty_374 ([1,1,11,18]++tail)

#print axioms hi3_empty_387

theorem hi3_empty_388 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,18]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_267 ([]++tail)
  · exact hi3_empty_264 ([]++tail)

#print axioms hi3_empty_388

theorem hi3_empty_389 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,18]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,18]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([1,1,11,18]++tail)
  · exact hi3_empty_388 ([]++tail)

#print axioms hi3_empty_389

theorem hi3_empty_390 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,18]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,18]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_389 ([]++tail)
  · exact hi3_empty_381 ([1,1,11,18]++tail)

#print axioms hi3_empty_390

theorem hi3_empty_391 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,1,1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_387 ([]++tail)
  · exact hi3_empty_390 ([]++tail)

#print axioms hi3_empty_391

theorem hi3_empty_392 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_127 ([]++tail)
  · exact hi3_empty_128 ([]++tail)

#print axioms hi3_empty_392

theorem hi3_empty_393 (tail : List Nat) :
    PrefixPortCover ([11,1,6,1]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,6,1]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_392 ([]++tail)

#print axioms hi3_empty_393

theorem hi3_empty_394 (tail : List Nat) :
    PrefixPortCover ([5,11,1,6,1]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,6,1]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([1,6,1]++tail)
  · exact hi3_empty_393 ([]++tail)

#print axioms hi3_empty_394

theorem hi3_empty_395 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,6,1]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_394 ([]++tail)
  · exact hi3_empty_374 ([1,6,1]++tail)

#print axioms hi3_empty_395

theorem hi3_empty_396 (tail : List Nat) :
    PrefixPortCover ([11,1,6,1]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,6,1]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_275 ([]++tail)
  · exact hi3_empty_272 ([]++tail)

#print axioms hi3_empty_396

theorem hi3_empty_397 (tail : List Nat) :
    PrefixPortCover ([5,11,1,6,1]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,6,1]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([1,6,1]++tail)
  · exact hi3_empty_396 ([]++tail)

#print axioms hi3_empty_397

theorem hi3_empty_398 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,6,1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,6,1]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_397 ([]++tail)
  · exact hi3_empty_381 ([1,6,1]++tail)

#print axioms hi3_empty_398

theorem hi3_empty_399 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,1,6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_395 ([]++tail)
  · exact hi3_empty_398 ([]++tail)

#print axioms hi3_empty_399

theorem hi3_empty_400 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_304 ([]++tail)
  · exact hi3_empty_305 ([]++tail)

#print axioms hi3_empty_400

theorem hi3_empty_401 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_307 ([]++tail)
  · exact hi3_empty_308 ([]++tail)

#print axioms hi3_empty_401

theorem hi3_empty_402 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_400 ([]++tail)
  · exact hi3_empty_401 ([]++tail)

#print axioms hi3_empty_402

theorem hi3_empty_403 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_101 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_297 ([]++tail)
  · exact hi3_empty_298 ([]++tail)

#print axioms hi3_empty_403

theorem hi3_empty_404 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_300 ([]++tail)
  · exact hi3_empty_301 ([]++tail)

#print axioms hi3_empty_404

theorem hi3_empty_405 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_403 ([]++tail)
  · exact hi3_empty_404 ([]++tail)

#print axioms hi3_empty_405

theorem hi3_empty_406 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_402 ([]++tail)
  · exact hi3_empty_405 ([]++tail)

#print axioms hi3_empty_406

theorem hi3_empty_407 (tail : List Nat) :
    PrefixPortCover ([11,5,11,11,4]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,11,4]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_406 ([]++tail)

#print axioms hi3_empty_407

theorem hi3_empty_408 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,11,4]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,11,4]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([5,11,11,4]++tail)
  · exact hi3_empty_407 ([]++tail)

#print axioms hi3_empty_408

theorem hi3_empty_409 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,11,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,11,4]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_408 ([]++tail)
  · exact hi3_empty_374 ([5,11,11,4]++tail)

#print axioms hi3_empty_409

theorem hi3_empty_410 (tail : List Nat) :
    PrefixPortCover ([11,5,11,11,4]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,11,4]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_311 ([]++tail)
  · exact hi3_empty_294 ([]++tail)

#print axioms hi3_empty_410

theorem hi3_empty_411 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,11,4]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,11,4]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([5,11,11,4]++tail)
  · exact hi3_empty_410 ([]++tail)

#print axioms hi3_empty_411

theorem hi3_empty_412 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,11,4]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,11,4]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_411 ([]++tail)
  · exact hi3_empty_381 ([5,11,11,4]++tail)

#print axioms hi3_empty_412

theorem hi3_empty_413 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,5,11,11,4]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_409 ([]++tail)
  · exact hi3_empty_412 ([]++tail)

#print axioms hi3_empty_413

theorem hi3_empty_414 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 1 0
    [] (fun _ => False) hi3_step_228 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_414

theorem hi3_empty_415 (tail : List Nat) :
    PrefixPortCover ([15,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([18]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_414 ([]++tail)
  · exact hi3_empty_327 ([]++tail)

#print axioms hi3_empty_415

theorem hi3_empty_416 (tail : List Nat) :
    PrefixPortCover ([11,15,18]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,18]++tail) [] 1 1 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_225 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([18]++tail)
  · exact hi3_empty_415 ([]++tail)

#print axioms hi3_empty_416

theorem hi3_empty_417 (tail : List Nat) :
    PrefixPortCover ([11,15]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15]++tail) [] 1 1 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_226 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_230 ([]++tail)
  · exact hi3_empty_231 ([]++tail)

#print axioms hi3_empty_417

theorem hi3_empty_418 (tail : List Nat) :
    PrefixPortCover ([5,11,15,18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,18]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_416 ([]++tail)
  · exact hi3_empty_417 ([18]++tail)

#print axioms hi3_empty_418

theorem hi3_empty_419 (tail : List Nat) :
    PrefixPortCover ([11,5,11,15,18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,15,18]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_418 ([]++tail)

#print axioms hi3_empty_419

theorem hi3_empty_420 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,15,18]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,15,18]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([5,11,15,18]++tail)
  · exact hi3_empty_419 ([]++tail)

#print axioms hi3_empty_420

theorem hi3_empty_421 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,15,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,15,18]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_420 ([]++tail)
  · exact hi3_empty_374 ([5,11,15,18]++tail)

#print axioms hi3_empty_421

theorem hi3_empty_422 (tail : List Nat) :
    PrefixPortCover ([11,5,11,15,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,15,18]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_333 ([]++tail)
  · exact hi3_empty_324 ([]++tail)

#print axioms hi3_empty_422

theorem hi3_empty_423 (tail : List Nat) :
    PrefixPortCover ([5,11,5,11,15,18]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,11,15,18]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([5,11,15,18]++tail)
  · exact hi3_empty_422 ([]++tail)

#print axioms hi3_empty_423

theorem hi3_empty_424 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,11,15,18]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,11,15,18]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_423 ([]++tail)
  · exact hi3_empty_381 ([5,11,15,18]++tail)

#print axioms hi3_empty_424

theorem hi3_empty_425 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,5,11,15,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_421 ([]++tail)
  · exact hi3_empty_424 ([]++tail)

#print axioms hi3_empty_425

theorem hi3_empty_426 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_229 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_426

theorem hi3_empty_427 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_230 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_427

theorem hi3_empty_428 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_227 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_426 ([]++tail)
  · exact hi3_empty_427 ([]++tail)

#print axioms hi3_empty_428

theorem hi3_empty_429 (tail : List Nat) :
    PrefixPortCover ([11,5,16]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,16]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_428 ([]++tail)

#print axioms hi3_empty_429

theorem hi3_empty_430 (tail : List Nat) :
    PrefixPortCover ([5,11,5,16]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,16]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([5,16]++tail)
  · exact hi3_empty_429 ([]++tail)

#print axioms hi3_empty_430

theorem hi3_empty_431 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,16]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,16]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_430 ([]++tail)
  · exact hi3_empty_374 ([5,16]++tail)

#print axioms hi3_empty_431

theorem hi3_empty_432 (tail : List Nat) :
    PrefixPortCover ([11,5,16]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,16]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_345 ([]++tail)
  · exact hi3_empty_340 ([]++tail)

#print axioms hi3_empty_432

theorem hi3_empty_433 (tail : List Nat) :
    PrefixPortCover ([5,11,5,16]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,5,16]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([5,16]++tail)
  · exact hi3_empty_432 ([]++tail)

#print axioms hi3_empty_433

theorem hi3_empty_434 (tail : List Nat) :
    PrefixPortCover ([6,5,11,5,16]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,5,16]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_433 ([]++tail)
  · exact hi3_empty_381 ([5,16]++tail)

#print axioms hi3_empty_434

theorem hi3_empty_435 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,5,16]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_431 ([]++tail)
  · exact hi3_empty_434 ([]++tail)

#print axioms hi3_empty_435

theorem hi3_empty_436 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 0 0
    [] (fun _ => False) hi3_step_231 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_436

theorem hi3_empty_437 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 1 1
    [] (fun _ => False) hi3_step_232 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_437

theorem hi3_empty_438 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 0 1 0 5
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_206 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_436 ([]++tail)
  · exact hi3_empty_437 ([]++tail)

#print axioms hi3_empty_438

theorem hi3_empty_439 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_438 ([]++tail)
  · exact hi3_empty_360 ([15]++tail)

#print axioms hi3_empty_439

theorem hi3_empty_440 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 0
    [] (fun _ => False) hi3_step_233 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_440

theorem hi3_empty_441 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 1 0
    [] (fun _ => False) hi3_step_234 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_441

theorem hi3_empty_442 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 1 0 1 5
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_211 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_440 ([]++tail)
  · exact hi3_empty_441 ([]++tail)

#print axioms hi3_empty_442

theorem hi3_empty_443 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([15]++tail)
  · exact hi3_empty_442 ([]++tail)

#print axioms hi3_empty_443

theorem hi3_empty_444 (tail : List Nat) :
    PrefixPortCover ([1,6,5,15]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,15]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_439 ([]++tail)
  · exact hi3_empty_443 ([]++tail)

#print axioms hi3_empty_444

theorem hi3_empty_445 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_235 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_445

theorem hi3_empty_446 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_236 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_446

theorem hi3_empty_447 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_445 ([]++tail)
  · exact hi3_empty_446 ([]++tail)

#print axioms hi3_empty_447

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
