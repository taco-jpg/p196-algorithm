import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04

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

theorem hi3_empty_256 (tail : List Nat) :
    PrefixPortCover ([1,1,11,14]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,14]++tail) [] 1 0 0 1 0
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_153 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_49 ([]++tail)
  · exact hi3_empty_50 ([11,14]++tail)

#print axioms hi3_empty_256

theorem hi3_empty_257 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,14]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_256 ([]++tail)

#print axioms hi3_empty_257

theorem hi3_empty_258 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,14]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([1,1,11,14]++tail)
  · exact hi3_empty_257 ([]++tail)

#print axioms hi3_empty_258

theorem hi3_empty_259 (tail : List Nat) :
    PrefixPortCover ([1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_67 ([]++tail)
  · exact hi3_empty_12 ([11,14]++tail)

#print axioms hi3_empty_259

theorem hi3_empty_260 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,14]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,14]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_259 ([]++tail)
  · exact hi3_empty_256 ([]++tail)

#print axioms hi3_empty_260

theorem hi3_empty_261 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,14]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,14]++tail)
  · exact hi3_empty_260 ([]++tail)

#print axioms hi3_empty_261

theorem hi3_empty_262 (tail : List Nat) :
    PrefixPortCover ([1,15,15,1,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,1,1,11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_258 ([]++tail)
  · exact hi3_empty_261 ([]++tail)

#print axioms hi3_empty_262

theorem hi3_empty_263 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,1,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,1,1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_262 ([]++tail)
  · exact hi3_empty_12 ([15,15,1,1,11,14]++tail)

#print axioms hi3_empty_263

theorem hi3_empty_264 (tail : List Nat) :
    PrefixPortCover ([1,1,11,18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,18]++tail) [] 1 0 0 1 0
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_153 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_85 ([]++tail)
  · exact hi3_empty_50 ([11,18]++tail)

#print axioms hi3_empty_264

theorem hi3_empty_265 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_264 ([]++tail)

#print axioms hi3_empty_265

theorem hi3_empty_266 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,18]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([1,1,11,18]++tail)
  · exact hi3_empty_265 ([]++tail)

#print axioms hi3_empty_266

theorem hi3_empty_267 (tail : List Nat) :
    PrefixPortCover ([1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_95 ([]++tail)
  · exact hi3_empty_12 ([11,18]++tail)

#print axioms hi3_empty_267

theorem hi3_empty_268 (tail : List Nat) :
    PrefixPortCover ([15,1,1,11,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,1,11,18]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_267 ([]++tail)
  · exact hi3_empty_264 ([]++tail)

#print axioms hi3_empty_268

theorem hi3_empty_269 (tail : List Nat) :
    PrefixPortCover ([15,15,1,1,11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,1,11,18]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,1,11,18]++tail)
  · exact hi3_empty_268 ([]++tail)

#print axioms hi3_empty_269

theorem hi3_empty_270 (tail : List Nat) :
    PrefixPortCover ([1,15,15,1,1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,1,1,11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_266 ([]++tail)
  · exact hi3_empty_269 ([]++tail)

#print axioms hi3_empty_270

theorem hi3_empty_271 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,1,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,1,1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_270 ([]++tail)
  · exact hi3_empty_12 ([15,15,1,1,11,18]++tail)

#print axioms hi3_empty_271

theorem hi3_empty_272 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 1 0 0 1 0
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_153 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_117 ([]++tail)
  · exact hi3_empty_120 ([]++tail)

#print axioms hi3_empty_272

theorem hi3_empty_273 (tail : List Nat) :
    PrefixPortCover ([15,1,6,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,6,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_272 ([]++tail)

#print axioms hi3_empty_273

theorem hi3_empty_274 (tail : List Nat) :
    PrefixPortCover ([15,15,1,6,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,6,1]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([1,6,1]++tail)
  · exact hi3_empty_273 ([]++tail)

#print axioms hi3_empty_274

theorem hi3_empty_275 (tail : List Nat) :
    PrefixPortCover ([1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_134 ([]++tail)
  · exact hi3_empty_135 ([]++tail)

#print axioms hi3_empty_275

theorem hi3_empty_276 (tail : List Nat) :
    PrefixPortCover ([15,1,6,1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([1,6,1]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_275 ([]++tail)
  · exact hi3_empty_272 ([]++tail)

#print axioms hi3_empty_276

theorem hi3_empty_277 (tail : List Nat) :
    PrefixPortCover ([15,15,1,6,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,1,6,1]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([1,6,1]++tail)
  · exact hi3_empty_276 ([]++tail)

#print axioms hi3_empty_277

theorem hi3_empty_278 (tail : List Nat) :
    PrefixPortCover ([1,15,15,1,6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,1,6,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_274 ([]++tail)
  · exact hi3_empty_277 ([]++tail)

#print axioms hi3_empty_278

theorem hi3_empty_279 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,1,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,1,6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_278 ([]++tail)
  · exact hi3_empty_12 ([15,15,1,6,1]++tail)

#print axioms hi3_empty_279

theorem hi3_empty_280 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_155 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_280

theorem hi3_empty_281 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 0 1 7
    [] (fun _ => False) hi3_step_156 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_281

theorem hi3_empty_282 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_280 ([]++tail)
  · exact hi3_empty_281 ([]++tail)

#print axioms hi3_empty_282

theorem hi3_empty_283 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_158 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_283

theorem hi3_empty_284 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_159 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_284

theorem hi3_empty_285 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_283 ([]++tail)
  · exact hi3_empty_284 ([]++tail)

#print axioms hi3_empty_285

theorem hi3_empty_286 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_161 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_282 ([]++tail)
  · exact hi3_empty_285 ([]++tail)

#print axioms hi3_empty_286

theorem hi3_empty_287 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_162 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_287

theorem hi3_empty_288 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_163 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_288

theorem hi3_empty_289 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 1 0 0 4
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_164 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_287 ([]++tail)
  · exact hi3_empty_288 ([]++tail)

#print axioms hi3_empty_289

theorem hi3_empty_290 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_165 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_290

theorem hi3_empty_291 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_166 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_291

theorem hi3_empty_292 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_290 ([]++tail)
  · exact hi3_empty_291 ([]++tail)

#print axioms hi3_empty_292

theorem hi3_empty_293 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_168 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_289 ([]++tail)
  · exact hi3_empty_292 ([]++tail)

#print axioms hi3_empty_293

theorem hi3_empty_294 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_286 ([]++tail)
  · exact hi3_empty_293 ([]++tail)

#print axioms hi3_empty_294

theorem hi3_empty_295 (tail : List Nat) :
    PrefixPortCover ([15,5,11,11,4]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,11,4]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_294 ([]++tail)

#print axioms hi3_empty_295

theorem hi3_empty_296 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,11,4]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,11,4]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,11,11,4]++tail)
  · exact hi3_empty_295 ([]++tail)

#print axioms hi3_empty_296

theorem hi3_empty_297 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 1 0 6
    [] (fun _ => False) hi3_step_170 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_297

theorem hi3_empty_298 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 0 1 1 7
    [] (fun _ => False) hi3_step_171 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_298

theorem hi3_empty_299 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_172 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_297 ([]++tail)
  · exact hi3_empty_298 ([]++tail)

#print axioms hi3_empty_299

theorem hi3_empty_300 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_173 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_300

theorem hi3_empty_301 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 0 1 6
    [] (fun _ => False) hi3_step_174 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_301

theorem hi3_empty_302 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_300 ([]++tail)
  · exact hi3_empty_301 ([]++tail)

#print axioms hi3_empty_302

theorem hi3_empty_303 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_299 ([]++tail)
  · exact hi3_empty_302 ([]++tail)

#print axioms hi3_empty_303

theorem hi3_empty_304 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_177 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_304

theorem hi3_empty_305 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_178 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_305

theorem hi3_empty_306 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_304 ([]++tail)
  · exact hi3_empty_305 ([]++tail)

#print axioms hi3_empty_306

theorem hi3_empty_307 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_180 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_307

theorem hi3_empty_308 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_181 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_308

theorem hi3_empty_309 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_307 ([]++tail)
  · exact hi3_empty_308 ([]++tail)

#print axioms hi3_empty_309

theorem hi3_empty_310 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_306 ([]++tail)
  · exact hi3_empty_309 ([]++tail)

#print axioms hi3_empty_310

theorem hi3_empty_311 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_303 ([]++tail)
  · exact hi3_empty_310 ([]++tail)

#print axioms hi3_empty_311

theorem hi3_empty_312 (tail : List Nat) :
    PrefixPortCover ([15,5,11,11,4]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,11,11,4]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_311 ([]++tail)
  · exact hi3_empty_294 ([]++tail)

#print axioms hi3_empty_312

theorem hi3_empty_313 (tail : List Nat) :
    PrefixPortCover ([15,15,5,11,11,4]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15,5,11,11,4]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([5,11,11,4]++tail)
  · exact hi3_empty_312 ([]++tail)

#print axioms hi3_empty_313

theorem hi3_empty_314 (tail : List Nat) :
    PrefixPortCover ([1,15,15,5,11,11,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,15,5,11,11,4]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_296 ([]++tail)
  · exact hi3_empty_313 ([]++tail)

#print axioms hi3_empty_314

theorem hi3_empty_315 (tail : List Nat) :
    PrefixPortCover ([1,1,15,15,5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,15,5,11,11,4]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_314 ([]++tail)
  · exact hi3_empty_12 ([15,15,5,11,11,4]++tail)

#print axioms hi3_empty_315

theorem hi3_empty_316 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_185 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_316

theorem hi3_empty_317 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_186 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_317

theorem hi3_empty_318 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 1 0
    [] (fun _ => False) hi3_step_187 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_318

theorem hi3_empty_319 (tail : List Nat) :
    PrefixPortCover ([15,18]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([18]++tail) [] 0 0 1 1 6
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_188 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_317 ([]++tail)
  · exact hi3_empty_318 ([]++tail)

#print axioms hi3_empty_319

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
