import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateAllowed01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths03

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

theorem hi3_path_336 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,15,15,15]) (hi3_empty_817 [])
  · exact hi3_path_335

#print axioms hi3_path_336

theorem hi3_path_337 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_332
  · exact hi3_path_336

#print axioms hi3_path_337

theorem hi3_path_338 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 1 2
      (hi3_outer_pred 0 [1,6,5,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,15]) hi3_step_439 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_325
  · exact hi3_path_337

#print axioms hi3_path_338

theorem hi3_path_339 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 0 [1,6,5]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 1 1 2
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5]) hi3_step_437 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_318
  · exact hi3_path_338

#print axioms hi3_path_339

theorem hi3_path_340 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6]) hi3_step_433 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_297
  · exact hi3_path_339

#print axioms hi3_path_340

theorem hi3_path_341 :
    PrefixPortCover [6,5,4,5,6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1]) := by
  refine prefix_cons_cover_of_edges 6 [5,4,5,6,6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_255
  · exact hi3_path_340

#print axioms hi3_path_341

theorem hi3_path_342 :
    PrefixPortCover [10,6,5,4,5,6,6,12] [] 1 0 0 0 7
      (hi3_outer_pred 0 []) := by
  refine prefix_cons_cover_of_edges 10 [6,5,4,5,6,6,12] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 []) hi3_step_379 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_170
  · exact hi3_path_341

#print axioms hi3_path_342

theorem hi3_path_345 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,10,10,11,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,10,11,1,1,9]) (hi3_excluded_86 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,10,11,1,1,14]) (hi3_excluded_85 (highThreePredecessorRows 1))

#print axioms hi3_path_345

theorem hi3_path_346 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_345
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_346

theorem hi3_path_349 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,10,11,1,6,9]) (hi3_excluded_87 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,10,11,1,6,9]) (hi3_excluded_87 (highThreePredecessorRows 1))

#print axioms hi3_path_349

theorem hi3_path_350 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,10,11,1,6]) (hi3_empty_819 [])
  · exact hi3_path_349

#print axioms hi3_path_350

theorem hi3_path_351 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,10,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_346
  · exact hi3_path_350

#print axioms hi3_path_351

theorem hi3_path_353 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,10,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,10,10,11,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,10,11,5,11,14]) (hi3_excluded_88 (highThreePredecessorRows 1))

#print axioms hi3_path_353

theorem hi3_path_356 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,10,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,11,5,11,18]) (hi3_excluded_89 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,11,5,11,18]) (hi3_excluded_89 (highThreePredecessorRows 1))

#print axioms hi3_path_356

theorem hi3_path_357 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_353
  · exact hi3_path_356

#print axioms hi3_path_357

theorem hi3_path_360 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,10,11,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,11,5,16,8]) hi3_allowed_101
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,11,5,16,8]) hi3_allowed_101

#print axioms hi3_path_360

theorem hi3_path_361 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,10,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,10,11,5,16]) (hi3_empty_820 [])
  · exact hi3_path_360

#print axioms hi3_path_361

theorem hi3_path_362 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,10,10,11]) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_357
  · exact hi3_path_361

#print axioms hi3_path_362

theorem hi3_path_363 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 1 [5,11,10,10]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10]) hi3_step_421 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_351
  · exact hi3_path_362

#print axioms hi3_path_363

theorem hi3_path_365 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,10,10,15,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,10,15,11,1,4]) (hi3_excluded_90 (highThreePredecessorRows 1))

#print axioms hi3_path_365

theorem hi3_path_368 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,10,15,11,1,9]) hi3_allowed_103
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,10,15,11,1,9]) hi3_allowed_103

#print axioms hi3_path_368

theorem hi3_path_369 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_365
  · exact hi3_path_368

#print axioms hi3_path_369

theorem hi3_path_370 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_369
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,11]) (hi3_empty_816 [])

#print axioms hi3_path_370

theorem hi3_path_373 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,10,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,10,10,15,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,4]) hi3_allowed_104
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,9]) hi3_allowed_105

#print axioms hi3_path_373

theorem hi3_path_376 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,10,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,8]) hi3_allowed_106
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,11,8]) hi3_allowed_106

#print axioms hi3_path_376

theorem hi3_path_377 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,10,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_373
  · exact hi3_path_376

#print axioms hi3_path_377

theorem hi3_path_380 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,10,15,15,15,18]) hi3_allowed_107
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,10,15,15,15,18]) hi3_allowed_107

#print axioms hi3_path_380

theorem hi3_path_381 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10,15,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,10,15,15,15]) (hi3_empty_817 [])
  · exact hi3_path_380

#print axioms hi3_path_381

theorem hi3_path_382 :
    PrefixPortCover [6,6,12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,10,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_377
  · exact hi3_path_381

#print axioms hi3_path_382

theorem hi3_path_383 :
    PrefixPortCover [5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 1 [5,11,10,10]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,10]) hi3_step_422 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_370
  · exact hi3_path_382

#print axioms hi3_path_383

theorem hi3_path_384 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 1 0 2
      (hi3_outer_pred 1 [5,11,10]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 1 0 2
    [(10,1,0),(10,1,1)] (hi3_outer_pred 1 [5,11,10]) hi3_step_442 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_363
  · exact hi3_path_383

#print axioms hi3_path_384

theorem hi3_path_386 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 1 [5,11,10,15,1,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,15,1,1,11,14]) (hi3_excluded_91 (highThreePredecessorRows 1))

#print axioms hi3_path_386

theorem hi3_path_389 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,1,1,11,18]) (hi3_excluded_92 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,1,1,11,18]) (hi3_excluded_92 (highThreePredecessorRows 1))

#print axioms hi3_path_389

theorem hi3_path_390 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_386
  · exact hi3_path_389

#print axioms hi3_path_390

theorem hi3_path_393 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,1,1,16,8]) hi3_allowed_110
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,1,1,16,8]) hi3_allowed_110

#print axioms hi3_path_393

theorem hi3_path_394 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,1,1,16]) (hi3_empty_820 [])
  · exact hi3_path_393

#print axioms hi3_path_394

theorem hi3_path_395 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,15,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_390
  · exact hi3_path_394

#print axioms hi3_path_395

theorem hi3_path_398 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,1,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 1 [5,11,10,15,1,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,15,1,6,1,9]) (hi3_excluded_94 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,15,1,6,1,14]) (hi3_excluded_93 (highThreePredecessorRows 1))

#print axioms hi3_path_398

theorem hi3_path_399 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 1 [5,11,10,15,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_398
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,1,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_399

theorem hi3_path_402 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,15,1,6,6,9]) hi3_allowed_113
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,15,1,6,6,9]) hi3_allowed_113

#print axioms hi3_path_402

theorem hi3_path_403 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,15,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,1,6,6]) (hi3_empty_819 [])
  · exact hi3_path_402

#print axioms hi3_path_403

theorem hi3_path_404 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 1 [5,11,10,15,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_399
  · exact hi3_path_403

#print axioms hi3_path_404

theorem hi3_path_405 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 0 1
      (hi3_outer_pred 1 [5,11,10,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 0 1
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,15]) hi3_step_424 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_395
  · exact hi3_path_404

#print axioms hi3_path_405

theorem hi3_path_408 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,10,15,5,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,4]) (hi3_excluded_95 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,9]) hi3_allowed_115

#print axioms hi3_path_408

theorem hi3_path_411 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,8]) hi3_allowed_116
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,11,8]) hi3_allowed_116

#print axioms hi3_path_411

theorem hi3_path_412 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_408
  · exact hi3_path_411

#print axioms hi3_path_412

theorem hi3_path_415 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,15,5,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,10,15,5,11,15,18]) (hi3_excluded_96 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,10,15,5,11,15,18]) (hi3_excluded_96 (highThreePredecessorRows 1))

#print axioms hi3_path_415

theorem hi3_path_416 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 1 [5,11,10,15,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,15,5,11,15]) (hi3_empty_817 [])
  · exact hi3_path_415

#print axioms hi3_path_416

theorem hi3_path_417 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 1 [5,11,10,15,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 1 [5,11,10,15,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_412
  · exact hi3_path_416

#print axioms hi3_path_417

theorem hi3_path_419 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,10,15,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,10,15,5,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,10,15,5,16,1,4]) (hi3_excluded_97 (highThreePredecessorRows 1))

#print axioms hi3_path_419

theorem hi3_path_422 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,10,15,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,10,15,5,16,1,9]) (hi3_excluded_98 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,10,15,5,16,1,9]) (hi3_excluded_98 (highThreePredecessorRows 1))

#print axioms hi3_path_422

theorem hi3_path_423 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 1 [5,11,10,15,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,10,15,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_419
  · exact hi3_path_422

#print axioms hi3_path_423

theorem hi3_path_424 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 1 [5,11,10,15,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 1 [5,11,10,15,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_423
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 1 [5,11,10,15,5,16]) (hi3_empty_821 [])

#print axioms hi3_path_424

theorem hi3_path_425 :
    PrefixPortCover [5,6,6,12] [] 1 1 0 1 2
      (hi3_outer_pred 1 [5,11,10,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 0 1 2
    [(5,1,0),(5,1,1)] (hi3_outer_pred 1 [5,11,10,15]) hi3_step_425 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_417
  · exact hi3_path_424

#print axioms hi3_path_425

theorem hi3_path_426 :
    PrefixPortCover [4,5,6,6,12] [] 1 0 1 1 3
      (hi3_outer_pred 1 [5,11,10]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 1 0 1 1 3
    [(15,0,0),(15,0,1)] (hi3_outer_pred 1 [5,11,10]) hi3_step_443 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_405
  · exact hi3_path_425

#print axioms hi3_path_426

theorem hi3_path_427 :
    PrefixPortCover [5,4,5,6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 1 0 1 0 3
    [(10,1,0),(10,1,1)] (hi3_outer_pred 1 [5,11]) hi3_step_441 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_384
  · exact hi3_path_426

#print axioms hi3_path_427

theorem hi3_path_429 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 1 [5,11,15,0,11,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 1 [5,11,15,0,11,11,1,4]) (hi3_excluded_99 (highThreePredecessorRows 1))

#print axioms hi3_path_429

theorem hi3_path_432 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 1 [5,11,15,0,11,11,1,9]) (hi3_excluded_100 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 1 [5,11,15,0,11,11,1,9]) (hi3_excluded_100 (highThreePredecessorRows 1))

#print axioms hi3_path_432

theorem hi3_path_433 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_429
  · exact hi3_path_432

#print axioms hi3_path_433

theorem hi3_path_434 :
    PrefixPortCover [6,6,12] [] 1 0 1 0 3
      (hi3_outer_pred 1 [5,11,15,0,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,0,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_433
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,11]) (hi3_empty_816 [])

#print axioms hi3_path_434

theorem hi3_path_437 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 1 [5,11,15,0,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 1 [5,11,15,0,11,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,4]) (hi3_excluded_101 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,9]) (hi3_excluded_103 (highThreePredecessorRows 1))

#print axioms hi3_path_437

theorem hi3_path_440 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 1 [5,11,15,0,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,8]) (hi3_excluded_102 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,11,8]) (hi3_excluded_102 (highThreePredecessorRows 1))

#print axioms hi3_path_440

theorem hi3_path_441 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 1 [5,11,15,0,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 1 [5,11,15,0,11,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_437
  · exact hi3_path_440

#print axioms hi3_path_441

theorem hi3_path_444 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 1 [5,11,15,0,11,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 1 [5,11,15,0,11,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 1 [5,11,15,0,11,15,15,18]) (hi3_excluded_104 (highThreePredecessorRows 1))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 1 [5,11,15,0,11,15,15,18]) (hi3_excluded_104 (highThreePredecessorRows 1))

#print axioms hi3_path_444

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
