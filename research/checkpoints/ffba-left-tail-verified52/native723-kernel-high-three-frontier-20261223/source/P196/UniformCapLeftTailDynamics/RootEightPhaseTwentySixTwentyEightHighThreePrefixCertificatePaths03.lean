import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps19
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateExcluded02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateAllowed01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificatePaths02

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

theorem hi3_path_225 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,5,11,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,5,11,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,11,15,11,8]) (hi3_excluded_56 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,11,15,11,8]) (hi3_excluded_56 (highThreePredecessorRows 0))

#print axioms hi3_path_225

theorem hi3_path_226 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,1,5,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,1,5,11,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_222
  · exact hi3_path_225

#print axioms hi3_path_226

theorem hi3_path_229 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,5,11,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,5,11,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,11,15,15,18]) (hi3_excluded_58 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,11,15,15,18]) (hi3_excluded_58 (highThreePredecessorRows 0))

#print axioms hi3_path_229

theorem hi3_path_230 :
    PrefixPortCover [6,12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,5,11,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,1,5,11,15]) hi3_step_395 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,1,5,11,15,15]) (hi3_empty_817 [])
  · exact hi3_path_229

#print axioms hi3_path_230

theorem hi3_path_231 :
    PrefixPortCover [6,6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,1,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_226
  · exact hi3_path_230

#print axioms hi3_path_231

theorem hi3_path_232 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 0 1
      (hi3_outer_pred 0 [1,6,1,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 0 1
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,5]) hi3_step_431 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_219
  · exact hi3_path_231

#print axioms hi3_path_232

theorem hi3_path_235 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,5,16,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,1,5,16,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,5,16,1,1,9]) (hi3_excluded_60 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,6,1,5,16,1,1,14]) (hi3_excluded_59 (highThreePredecessorRows 0))

#print axioms hi3_path_235

theorem hi3_path_236 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,1,5,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_235
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,5,16,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_236

theorem hi3_path_239 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,5,16,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,1,5,16,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,1,5,16,1,6,9]) (hi3_excluded_61 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,1,5,16,1,6,9]) (hi3_excluded_61 (highThreePredecessorRows 0))

#print axioms hi3_path_239

theorem hi3_path_240 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,1,5,16,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,1,5,16,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,5,16,1,6]) (hi3_empty_819 [])
  · exact hi3_path_239

#print axioms hi3_path_240

theorem hi3_path_241 :
    PrefixPortCover [6,6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,1,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_236
  · exact hi3_path_240

#print axioms hi3_path_241

theorem hi3_path_243 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,1,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,1,5,16,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,1,5,16,5,11,14]) (hi3_excluded_62 (highThreePredecessorRows 0))

#print axioms hi3_path_243

theorem hi3_path_246 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,1,5,16,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,16,5,11,18]) (hi3_excluded_63 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,16,5,11,18]) (hi3_excluded_63 (highThreePredecessorRows 0))

#print axioms hi3_path_246

theorem hi3_path_247 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,6,1,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_243
  · exact hi3_path_246

#print axioms hi3_path_247

theorem hi3_path_250 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,5,16,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,1,5,16,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,1,5,16,5,16,8]) (hi3_excluded_64 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,1,5,16,5,16,8]) (hi3_excluded_64 (highThreePredecessorRows 0))

#print axioms hi3_path_250

theorem hi3_path_251 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,6,1,5,16,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,5,16,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,1,5,16,5,16]) (hi3_empty_820 [])
  · exact hi3_path_250

#print axioms hi3_path_251

theorem hi3_path_252 :
    PrefixPortCover [6,6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,1,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,1,5,16]) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_247
  · exact hi3_path_251

#print axioms hi3_path_252

theorem hi3_path_253 :
    PrefixPortCover [5,6,6,12] [] 0 1 1 1 2
      (hi3_outer_pred 0 [1,6,1,5]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 0 1 1 1 2
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,1,5]) hi3_step_432 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_241
  · exact hi3_path_252

#print axioms hi3_path_253

theorem hi3_path_254 :
    PrefixPortCover [4,5,6,6,12] [] 0 0 0 1 3
      (hi3_outer_pred 0 [1,6,1]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 0 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,1]) hi3_step_430 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_232
  · exact hi3_path_253

#print axioms hi3_path_254

theorem hi3_path_255 :
    PrefixPortCover [5,4,5,6,6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6]) := by
  refine prefix_cons_cover_of_edges 5 [4,5,6,6,12] [] 0 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6]) hi3_step_426 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_212
  · exact hi3_path_254

#print axioms hi3_path_255

theorem hi3_path_257 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,5,11,1,1,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,11,1,1,11,14]) (hi3_excluded_65 (highThreePredecessorRows 0))

#print axioms hi3_path_257

theorem hi3_path_260 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,1,1,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,1,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,1,1,11,18]) (hi3_excluded_66 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,1,1,11,18]) (hi3_excluded_66 (highThreePredecessorRows 0))

#print axioms hi3_path_260

theorem hi3_path_261 :
    PrefixPortCover [6,12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 0 3
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,1]) hi3_step_414 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_257
  · exact hi3_path_260

#print axioms hi3_path_261

theorem hi3_path_264 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,1,1,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,1,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,1,1,16,8]) hi3_allowed_74
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,1,1,16,8]) hi3_allowed_74

#print axioms hi3_path_264

theorem hi3_path_265 :
    PrefixPortCover [6,12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,1,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 1 1 4
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,5,11,1,1]) hi3_step_415 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,1,1,16]) (hi3_empty_820 [])
  · exact hi3_path_264

#print axioms hi3_path_265

theorem hi3_path_266 :
    PrefixPortCover [6,6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,5,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_261
  · exact hi3_path_265

#print axioms hi3_path_266

theorem hi3_path_269 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,1,6,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,5,11,1,6,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,11,1,6,1,9]) (hi3_excluded_68 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,11,1,6,1,14]) (hi3_excluded_67 (highThreePredecessorRows 0))

#print axioms hi3_path_269

theorem hi3_path_270 :
    PrefixPortCover [6,12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,5,11,1,6]) hi3_step_417 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_269
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,1,6,1]) (hi3_empty_818 [])

#print axioms hi3_path_270

theorem hi3_path_273 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,1,6,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,11,1,6,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,11,1,6,6,9]) hi3_allowed_77
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,11,1,6,6,9]) hi3_allowed_77

#print axioms hi3_path_273

theorem hi3_path_274 :
    PrefixPortCover [6,12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,1,6]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,5,11,1,6]) hi3_step_418 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,1,6,6]) (hi3_empty_819 [])
  · exact hi3_path_273

#print axioms hi3_path_274

theorem hi3_path_275 :
    PrefixPortCover [6,6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,5,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_270
  · exact hi3_path_274

#print axioms hi3_path_275

theorem hi3_path_276 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 0 2
      (hi3_outer_pred 0 [1,6,5,11]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,11]) hi3_step_435 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_266
  · exact hi3_path_275

#print axioms hi3_path_276

theorem hi3_path_279 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,5,11,5,11,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,4]) (hi3_excluded_69 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,9]) hi3_allowed_79

#print axioms hi3_path_279

theorem hi3_path_282 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,11,5,11,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,11,5,11,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,8]) hi3_allowed_80
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,11,8]) hi3_allowed_80

#print axioms hi3_path_282

theorem hi3_path_283 :
    PrefixPortCover [6,12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 0 3
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,11,5,11]) hi3_step_384 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_279
  · exact hi3_path_282

#print axioms hi3_path_283

theorem hi3_path_286 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,11,5,11,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,11,5,11,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,11,5,11,15,18]) (hi3_excluded_70 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,11,5,11,15,18]) (hi3_excluded_70 (highThreePredecessorRows 0))

#print axioms hi3_path_286

theorem hi3_path_287 :
    PrefixPortCover [6,12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,11,5,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 1 1 4
    [(15,1,0),(15,1,1)] (hi3_outer_pred 0 [1,6,5,11,5,11]) hi3_step_391 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,11,5,11,15]) (hi3_empty_817 [])
  · exact hi3_path_286

#print axioms hi3_path_287

theorem hi3_path_288 :
    PrefixPortCover [6,6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,5,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_283
  · exact hi3_path_287

#print axioms hi3_path_288

theorem hi3_path_290 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,5,11,5,16,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,11,5,16,1,4]) (hi3_excluded_71 (highThreePredecessorRows 0))

#print axioms hi3_path_290

theorem hi3_path_293 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,11,5,16,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,11,5,16,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,11,5,16,1,9]) (hi3_excluded_72 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,11,5,16,1,9]) (hi3_excluded_72 (highThreePredecessorRows 0))

#print axioms hi3_path_293

theorem hi3_path_294 :
    PrefixPortCover [6,12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,11,5,16]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,11,5,16]) hi3_step_399 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_290
  · exact hi3_path_293

#print axioms hi3_path_294

theorem hi3_path_295 :
    PrefixPortCover [6,6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,5,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_294
  · exact hi3_cover_false_elim [6,12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,11,5,16]) (hi3_empty_821 [])

#print axioms hi3_path_295

theorem hi3_path_296 :
    PrefixPortCover [5,6,6,12] [] 1 0 0 1 3
      (hi3_outer_pred 0 [1,6,5,11]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 0 0 1 3
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,5,11]) hi3_step_436 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_288
  · exact hi3_path_295

#print axioms hi3_path_296

theorem hi3_path_297 :
    PrefixPortCover [4,5,6,6,12] [] 0 1 1 0 1
      (hi3_outer_pred 0 [1,6,5]) := by
  refine prefix_cons_cover_of_edges 4 [5,6,6,12] [] 0 1 1 0 1
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5]) hi3_step_434 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_276
  · exact hi3_path_296

#print axioms hi3_path_297

theorem hi3_path_300 :
    PrefixPortCover [12] [] 0 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,15,11,1,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 3
    [(9,1,0),(14,1,0)] (hi3_outer_pred 0 [1,6,5,15,11,1,1]) hi3_step_400 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,15,11,1,1,9]) (hi3_excluded_74 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,15,11,1,1,14]) (hi3_excluded_73 (highThreePredecessorRows 0))

#print axioms hi3_path_300

theorem hi3_path_301 :
    PrefixPortCover [6,12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 0 3
    [(1,1,0),(1,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,1]) hi3_step_380 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_300
  · exact hi3_cover_false_elim [12] [] 0 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,15,11,1,1]) (hi3_empty_818 [])

#print axioms hi3_path_301

theorem hi3_path_304 :
    PrefixPortCover [12] [] 0 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,15,11,1,6]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 3
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,15,11,1,6]) hi3_step_404 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,15,11,1,6,9]) (hi3_excluded_75 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,15,11,1,6,9]) (hi3_excluded_75 (highThreePredecessorRows 0))

#print axioms hi3_path_304

theorem hi3_path_305 :
    PrefixPortCover [6,12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,11,1]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 0 0 1 4
    [(6,0,0),(6,0,1)] (hi3_outer_pred 0 [1,6,5,15,11,1]) hi3_step_402 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 0 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,15,11,1,6]) (hi3_empty_819 [])
  · exact hi3_path_304

#print axioms hi3_path_305

theorem hi3_path_306 :
    PrefixPortCover [6,6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_301
  · exact hi3_path_305

#print axioms hi3_path_306

theorem hi3_path_308 :
    PrefixPortCover [12] [] 1 0 1 0 3
      (hi3_outer_pred 0 [1,6,5,15,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 3
    [(14,0,0)] (hi3_outer_pred 0 [1,6,5,15,11,5,11]) hi3_step_407 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,15,11,5,11,14]) (hi3_excluded_76 (highThreePredecessorRows 0))

#print axioms hi3_path_308

theorem hi3_path_311 :
    PrefixPortCover [12] [] 1 0 1 1 4
      (hi3_outer_pred 0 [1,6,5,15,11,5,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 4
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,5,11]) hi3_step_408 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,11,5,11,18]) (hi3_excluded_77 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,11,5,11,18]) (hi3_excluded_77 (highThreePredecessorRows 0))

#print axioms hi3_path_311

theorem hi3_path_312 :
    PrefixPortCover [6,12] [] 0 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,5]) hi3_step_406 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_308
  · exact hi3_path_311

#print axioms hi3_path_312

theorem hi3_path_315 :
    PrefixPortCover [12] [] 1 1 0 1 3
      (hi3_outer_pred 0 [1,6,5,15,11,5,16]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 3
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,15,11,5,16]) hi3_step_411 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,11,5,16,8]) (hi3_excluded_78 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,11,5,16,8]) (hi3_excluded_78 (highThreePredecessorRows 0))

#print axioms hi3_path_315

theorem hi3_path_316 :
    PrefixPortCover [6,12] [] 0 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,11,5]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (hi3_outer_pred 0 [1,6,5,15,11,5]) hi3_step_409 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_cover_false_elim [12] [] 1 1 0 0 2
      (hi3_outer_pred 0 [1,6,5,15,11,5,16]) (hi3_empty_820 [])
  · exact hi3_path_315

#print axioms hi3_path_316

theorem hi3_path_317 :
    PrefixPortCover [6,6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (hi3_outer_pred 0 [1,6,5,15,11]) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_312
  · exact hi3_path_316

#print axioms hi3_path_317

theorem hi3_path_318 :
    PrefixPortCover [5,6,6,12] [] 1 1 1 0 1
      (hi3_outer_pred 0 [1,6,5,15]) := by
  refine prefix_cons_cover_of_edges 5 [6,6,12] [] 1 1 1 0 1
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,15]) hi3_step_438 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_306
  · exact hi3_path_317

#print axioms hi3_path_318

theorem hi3_path_320 :
    PrefixPortCover [12] [] 0 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 3
    [(4,1,0)] (hi3_outer_pred 0 [1,6,5,15,15,11,1]) hi3_step_386 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact prefix_nil_cover [] 0 0 1 0 9
      (hi3_outer_pred 0 [1,6,5,15,15,11,1,4]) (hi3_excluded_79 (highThreePredecessorRows 0))

#print axioms hi3_path_320

theorem hi3_path_323 :
    PrefixPortCover [12] [] 0 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,15,11,1]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 4
    [(9,0,0),(9,0,1)] (hi3_outer_pred 0 [1,6,5,15,15,11,1]) hi3_step_387 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 0 0 8
      (hi3_outer_pred 0 [1,6,5,15,15,11,1,9]) (hi3_excluded_80 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 0 1 9
      (hi3_outer_pred 0 [1,6,5,15,15,11,1,9]) (hi3_excluded_80 (highThreePredecessorRows 0))

#print axioms hi3_path_323

theorem hi3_path_324 :
    PrefixPortCover [6,12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,15,11]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 0 0 0 3
    [(1,0,0),(1,0,1)] (hi3_outer_pred 0 [1,6,5,15,15,11]) hi3_step_385 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_320
  · exact hi3_path_323

#print axioms hi3_path_324

theorem hi3_path_325 :
    PrefixPortCover [6,6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [6,12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_324
  · exact hi3_cover_false_elim [6,12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,15,11]) (hi3_empty_816 [])

#print axioms hi3_path_325

theorem hi3_path_328 :
    PrefixPortCover [12] [] 1 0 0 0 3
      (hi3_outer_pred 0 [1,6,5,15,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 3
    [(4,0,0),(9,0,0)] (hi3_outer_pred 0 [1,6,5,15,15,15,11]) hi3_step_393 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,4]) (hi3_excluded_81 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 0 0 0 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,9]) (hi3_excluded_83 (highThreePredecessorRows 0))

#print axioms hi3_path_328

theorem hi3_path_331 :
    PrefixPortCover [12] [] 1 0 0 1 4
      (hi3_outer_pred 0 [1,6,5,15,15,15,11]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 4
    [(8,1,0),(8,1,1)] (hi3_outer_pred 0 [1,6,5,15,15,15,11]) hi3_step_394 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 0 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,8]) (hi3_excluded_82 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 0 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,11,8]) (hi3_excluded_82 (highThreePredecessorRows 0))

#print axioms hi3_path_331

theorem hi3_path_332 :
    PrefixPortCover [6,12] [] 1 1 1 0 2
      (hi3_outer_pred 0 [1,6,5,15,15,15]) := by
  refine prefix_cons_cover_of_edges 6 [12] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (hi3_outer_pred 0 [1,6,5,15,15,15]) hi3_step_392 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_path_328
  · exact hi3_path_331

#print axioms hi3_path_332

theorem hi3_path_335 :
    PrefixPortCover [12] [] 1 1 1 1 3
      (hi3_outer_pred 0 [1,6,5,15,15,15,15]) := by
  refine prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 3
    [(18,1,0),(18,1,1)] (hi3_outer_pred 0 [1,6,5,15,15,15,15]) hi3_step_397 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact prefix_nil_cover [] 1 1 1 0 8
      (hi3_outer_pred 0 [1,6,5,15,15,15,15,18]) (hi3_excluded_84 (highThreePredecessorRows 0))
  · exact prefix_nil_cover [] 1 1 1 1 9
      (hi3_outer_pred 0 [1,6,5,15,15,15,15,18]) (hi3_excluded_84 (highThreePredecessorRows 0))

#print axioms hi3_path_335

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
