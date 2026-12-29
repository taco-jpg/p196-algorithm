import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps09
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05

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

theorem hi3_empty_320 (tail : List Nat) :
    PrefixPortCover ([11,15,18]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,18]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_316 ([18]++tail)
  · exact hi3_empty_319 ([]++tail)

#print axioms hi3_empty_320

theorem hi3_empty_321 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 4
    [] (fun _ => False) hi3_step_189 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_321

theorem hi3_empty_322 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 5
    [] (fun _ => False) hi3_step_190 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_322

theorem hi3_empty_323 (tail : List Nat) :
    PrefixPortCover ([11,15]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_321 ([]++tail)
  · exact hi3_empty_322 ([]++tail)

#print axioms hi3_empty_323

theorem hi3_empty_324 (tail : List Nat) :
    PrefixPortCover ([5,11,15,18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,18]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_320 ([]++tail)
  · exact hi3_empty_323 ([18]++tail)

#print axioms hi3_empty_324

theorem hi3_empty_325 (tail : List Nat) :
    PrefixPortCover ([15,5,11,15,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,15,18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_324 ([]++tail)

#print axioms hi3_empty_325

theorem hi3_empty_326 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,15,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,15,18]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,11,15,18]++tail)
  · exact hi3_empty_325 ([]++tail)

#print axioms hi3_empty_326

theorem hi3_empty_327 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 0 1 0
    [] (fun _ => False) hi3_step_191 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_327

theorem hi3_empty_328 (tail : List Nat) :
    PrefixPortCover ([15,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_327 ([]++tail)

#print axioms hi3_empty_328

theorem hi3_empty_329 (tail : List Nat) :
    PrefixPortCover ([11,15,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([18]++tail)
  · exact hi3_empty_328 ([]++tail)

#print axioms hi3_empty_329

theorem hi3_empty_330 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_192 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_330

theorem hi3_empty_331 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 1 5
    [] (fun _ => False) hi3_step_193 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_331

theorem hi3_empty_332 (tail : List Nat) :
    PrefixPortCover ([11,15]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_330 ([]++tail)
  · exact hi3_empty_331 ([]++tail)

#print axioms hi3_empty_332

theorem hi3_empty_333 (tail : List Nat) :
    PrefixPortCover ([5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_329 ([]++tail)
  · exact hi3_empty_332 ([18]++tail)

#print axioms hi3_empty_333

theorem hi3_empty_334 (tail : List Nat) :
    PrefixPortCover ([15,5,11,15,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,15,18]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_333 ([]++tail)
  · exact hi3_empty_324 ([]++tail)

#print axioms hi3_empty_334

theorem hi3_empty_335 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,15,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,15,18]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,15,18]++tail)
  · exact hi3_empty_334 ([]++tail)

#print axioms hi3_empty_335

theorem hi3_empty_336 (tail : List Nat) :
    PrefixPortCover ([1,15,15,5,11,15,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,5,11,15,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_326 ([]++tail)
  · exact hi3_empty_335 ([]++tail)

#print axioms hi3_empty_336

theorem hi3_empty_337 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,5,11,15,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,5,11,15,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_336 ([]++tail)
  · exact hi3_empty_12 ([15,15,5,11,15,18]++tail)

#print axioms hi3_empty_337

theorem hi3_empty_338 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_194 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_338

theorem hi3_empty_339 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_195 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_339

theorem hi3_empty_340 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_338 ([]++tail)
  · exact hi3_empty_339 ([]++tail)

#print axioms hi3_empty_340

theorem hi3_empty_341 (tail : List Nat) :
    PrefixPortCover ([15,5,16]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,16]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_340 ([]++tail)

#print axioms hi3_empty_341

theorem hi3_empty_342 (tail : List Nat) :
    PrefixPortCover ([15,15,5,16]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,16]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,16]++tail)
  · exact hi3_empty_341 ([]++tail)

#print axioms hi3_empty_342

theorem hi3_empty_343 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_196 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_343

theorem hi3_empty_344 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_197 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_344

theorem hi3_empty_345 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_343 ([]++tail)
  · exact hi3_empty_344 ([]++tail)

#print axioms hi3_empty_345

theorem hi3_empty_346 (tail : List Nat) :
    PrefixPortCover ([15,5,16]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,16]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_345 ([]++tail)
  · exact hi3_empty_340 ([]++tail)

#print axioms hi3_empty_346

theorem hi3_empty_347 (tail : List Nat) :
    PrefixPortCover ([15,15,5,16]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,16]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,16]++tail)
  · exact hi3_empty_346 ([]++tail)

#print axioms hi3_empty_347

theorem hi3_empty_348 (tail : List Nat) :
    PrefixPortCover ([1,15,15,5,16]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,5,16]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_342 ([]++tail)
  · exact hi3_empty_347 ([]++tail)

#print axioms hi3_empty_348

theorem hi3_empty_349 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,5,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,5,16]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_348 ([]++tail)
  · exact hi3_empty_12 ([15,15,5,16]++tail)

#print axioms hi3_empty_349

theorem hi3_empty_350 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 5
    [] (fun _ => False) hi3_step_198 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_350

theorem hi3_empty_351 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 6
    [] (fun _ => False) hi3_step_199 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_351

theorem hi3_empty_352 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_350 ([]++tail)
  · exact hi3_empty_351 ([]++tail)

#print axioms hi3_empty_352

theorem hi3_empty_353 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_201 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_353

theorem hi3_empty_354 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 5
    [] (fun _ => False) hi3_step_202 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_354

theorem hi3_empty_355 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_353 ([]++tail)
  · exact hi3_empty_354 ([]++tail)

#print axioms hi3_empty_355

theorem hi3_empty_356 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_352 ([]++tail)
  · exact hi3_empty_355 ([]++tail)

#print axioms hi3_empty_356

theorem hi3_empty_357 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 0 0
    [] (fun _ => False) hi3_step_204 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_357

theorem hi3_empty_358 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 1 1 1
    [] (fun _ => False) hi3_step_205 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_358

theorem hi3_empty_359 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 0 1 0 5
    [(9,1,0),(9,1,1)] (fun _ => False) hi3_step_206 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_357 ([]++tail)
  · exact hi3_empty_358 ([]++tail)

#print axioms hi3_empty_359

theorem hi3_empty_360 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 1 1 6
    [] (fun _ => False) hi3_step_207 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_360

theorem hi3_empty_361 (tail : List Nat) :
    PrefixPortCover ([6,5,11]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11]++tail) [] 0 0 1 0 1
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_200 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_359 ([]++tail)
  · exact hi3_empty_360 ([11]++tail)

#print axioms hi3_empty_361

theorem hi3_empty_362 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 0 0 4
    [] (fun _ => False) hi3_step_208 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_362

theorem hi3_empty_363 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 1 0
    [] (fun _ => False) hi3_step_209 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_363

theorem hi3_empty_364 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 1 0
    [] (fun _ => False) hi3_step_210 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_364

theorem hi3_empty_365 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 0 1 5
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_211 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_363 ([]++tail)
  · exact hi3_empty_364 ([]++tail)

#print axioms hi3_empty_365

theorem hi3_empty_366 (tail : List Nat) :
    PrefixPortCover ([6,5,11]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([11]++tail)
  · exact hi3_empty_365 ([]++tail)

#print axioms hi3_empty_366

theorem hi3_empty_367 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_361 ([]++tail)
  · exact hi3_empty_366 ([]++tail)

#print axioms hi3_empty_367

theorem hi3_empty_368 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_212 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_368

theorem hi3_empty_369 (tail : List Nat) :
    PrefixPortCover ([1,1,11,14]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,14]++tail) [] 0 0 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_213 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_57 ([]++tail)
  · exact hi3_empty_58 ([11,14]++tail)

#print axioms hi3_empty_369

theorem hi3_empty_370 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,14]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,14]++tail) [] 0 0 0 1 2
    [(4,1,1)] (fun _ => False) hi3_step_214 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_369 ([]++tail)

#print axioms hi3_empty_370

theorem hi3_empty_371 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,14]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,14]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_368 ([1,1,11,14]++tail)
  · exact hi3_empty_370 ([]++tail)

#print axioms hi3_empty_371

theorem hi3_empty_372 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 0 0
    [] (fun _ => False) hi3_step_216 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_372

theorem hi3_empty_373 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 1 1 1
    [] (fun _ => False) hi3_step_217 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_373

theorem hi3_empty_374 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 0 0 1 5
    [(4,1,0),(4,1,1)] (fun _ => False) hi3_step_218 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_372 ([]++tail)
  · exact hi3_empty_373 ([]++tail)

#print axioms hi3_empty_374

theorem hi3_empty_375 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,14]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_371 ([]++tail)
  · exact hi3_empty_374 ([1,1,11,14]++tail)

#print axioms hi3_empty_375

theorem hi3_empty_376 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_219 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_376

theorem hi3_empty_377 (tail : List Nat) :
    PrefixPortCover ([11,1,1,11,14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,1,11,14]++tail) [] 1 0 0 1 2
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_220 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_259 ([]++tail)
  · exact hi3_empty_256 ([]++tail)

#print axioms hi3_empty_377

theorem hi3_empty_378 (tail : List Nat) :
    PrefixPortCover ([5,11,1,1,11,14]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,1,1,11,14]++tail) [] 1 1 1 0 3
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_221 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_376 ([1,1,11,14]++tail)
  · exact hi3_empty_377 ([]++tail)

#print axioms hi3_empty_378

theorem hi3_empty_379 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 1 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 1 0 0
    [] (fun _ => False) hi3_step_222 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_379

theorem hi3_empty_380 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 1 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 1 1 1
    [] (fun _ => False) hi3_step_223 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_380

theorem hi3_empty_381 (tail : List Nat) :
    PrefixPortCover ([5,11]++tail) [] 1 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11]++tail) [] 1 1 1 1 4
    [(14,1,0),(14,1,1)] (fun _ => False) hi3_step_224 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_379 ([]++tail)
  · exact hi3_empty_380 ([]++tail)

#print axioms hi3_empty_381

theorem hi3_empty_382 (tail : List Nat) :
    PrefixPortCover ([6,5,11,1,1,11,14]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,11,1,1,11,14]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_378 ([]++tail)
  · exact hi3_empty_381 ([1,1,11,14]++tail)

#print axioms hi3_empty_382

theorem hi3_empty_383 (tail : List Nat) :
    PrefixPortCover ([1,6,5,11,1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,11,1,1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_375 ([]++tail)
  · exact hi3_empty_382 ([]++tail)

#print axioms hi3_empty_383

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
