import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03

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

theorem hi3_empty_192 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_130 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_192

theorem hi3_empty_193 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_131 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_193

theorem hi3_empty_194 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 0 0 0 5
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_109 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_192 ([]++tail)
  · exact hi3_empty_193 ([]++tail)

#print axioms hi3_empty_194

theorem hi3_empty_195 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_132 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_48 ([]++tail)
  · exact hi3_empty_66 ([]++tail)

#print axioms hi3_empty_195

theorem hi3_empty_196 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_133 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_196

theorem hi3_empty_197 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_195 ([]++tail)
  · exact hi3_empty_196 ([11,14]++tail)

#print axioms hi3_empty_197

theorem hi3_empty_198 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_194 ([11,14]++tail)
  · exact hi3_empty_197 ([]++tail)

#print axioms hi3_empty_198

theorem hi3_empty_199 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_134 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_199

theorem hi3_empty_200 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 0 1 7
    [] (fun _ => False) hi3_step_135 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_200

theorem hi3_empty_201 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 1 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_116 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_199 ([]++tail)
  · exact hi3_empty_200 ([]++tail)

#print axioms hi3_empty_201

theorem hi3_empty_202 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 1 1 1 0 5
    [(14,0,0)] (fun _ => False) hi3_step_136 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_202

theorem hi3_empty_203 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_137 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_203

theorem hi3_empty_204 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 1 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_119 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_202 ([]++tail)
  · exact hi3_empty_203 ([11,14]++tail)

#print axioms hi3_empty_204

theorem hi3_empty_205 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_201 ([11,14]++tail)
  · exact hi3_empty_204 ([]++tail)

#print axioms hi3_empty_205

theorem hi3_empty_206 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,14]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_198 ([]++tail)
  · exact hi3_empty_205 ([]++tail)

#print axioms hi3_empty_206

theorem hi3_empty_207 (tail : List Nat) :
    PrefixPortCover ([1,15,10,11,5,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,11,5,11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_191 ([]++tail)
  · exact hi3_empty_206 ([]++tail)

#print axioms hi3_empty_207

theorem hi3_empty_208 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,5,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,11,5,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_207 ([]++tail)
  · exact hi3_empty_12 ([15,10,11,5,11,14]++tail)

#print axioms hi3_empty_208

theorem hi3_empty_209 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 0 1 0 0 5
    [(4,1,0)] (fun _ => False) hi3_step_124 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_84 ([]++tail)

#print axioms hi3_empty_209

theorem hi3_empty_210 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_209 ([]++tail)
  · exact hi3_empty_181 ([11,18]++tail)

#print axioms hi3_empty_210

theorem hi3_empty_211 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,18]++tail)
  · exact hi3_empty_210 ([]++tail)

#print axioms hi3_empty_211

theorem hi3_empty_212 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_128 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_75 ([]++tail)
  · exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_212

theorem hi3_empty_213 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_212 ([]++tail)
  · exact hi3_empty_188 ([11,18]++tail)

#print axioms hi3_empty_213

theorem hi3_empty_214 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,18]++tail)
  · exact hi3_empty_213 ([]++tail)

#print axioms hi3_empty_214

theorem hi3_empty_215 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,18]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_211 ([]++tail)
  · exact hi3_empty_214 ([]++tail)

#print axioms hi3_empty_215

theorem hi3_empty_216 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_132 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_84 ([]++tail)
  · exact hi3_empty_94 ([]++tail)

#print axioms hi3_empty_216

theorem hi3_empty_217 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_216 ([]++tail)
  · exact hi3_empty_196 ([11,18]++tail)

#print axioms hi3_empty_217

theorem hi3_empty_218 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_194 ([11,18]++tail)
  · exact hi3_empty_217 ([]++tail)

#print axioms hi3_empty_218

theorem hi3_empty_219 (tail : List Nat) :
    PrefixPortCover ([5,11,18]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,18]++tail) [] 1 1 1 0 5
    [(14,0,0)] (fun _ => False) hi3_step_136 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_219

theorem hi3_empty_220 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 1 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_119 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_219 ([]++tail)
  · exact hi3_empty_203 ([11,18]++tail)

#print axioms hi3_empty_220

theorem hi3_empty_221 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_201 ([11,18]++tail)
  · exact hi3_empty_220 ([]++tail)

#print axioms hi3_empty_221

theorem hi3_empty_222 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,18]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_218 ([]++tail)
  · exact hi3_empty_221 ([]++tail)

#print axioms hi3_empty_222

theorem hi3_empty_223 (tail : List Nat) :
    PrefixPortCover ([1,15,10,11,5,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,11,5,11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_215 ([]++tail)
  · exact hi3_empty_222 ([]++tail)

#print axioms hi3_empty_223

theorem hi3_empty_224 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,5,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,11,5,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_223 ([]++tail)
  · exact hi3_empty_12 ([15,10,11,5,11,18]++tail)

#print axioms hi3_empty_224

theorem hi3_empty_225 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 0 5
    [] (fun _ => False) hi3_step_138 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_225

theorem hi3_empty_226 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 0 1 0
    [] (fun _ => False) hi3_step_139 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_226

theorem hi3_empty_227 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 0 0 1 0
    [] (fun _ => False) hi3_step_140 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_227

theorem hi3_empty_228 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_226 ([]++tail)
  · exact hi3_empty_227 ([]++tail)

#print axioms hi3_empty_228

theorem hi3_empty_229 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([11]++tail)
  · exact hi3_empty_228 ([]++tail)

#print axioms hi3_empty_229

theorem hi3_empty_230 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 4
    [] (fun _ => False) hi3_step_142 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_230

theorem hi3_empty_231 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 1 5
    [] (fun _ => False) hi3_step_143 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_231

theorem hi3_empty_232 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_230 ([]++tail)
  · exact hi3_empty_231 ([]++tail)

#print axioms hi3_empty_232

theorem hi3_empty_233 (tail : List Nat) :
    PrefixPortCover ([15,10,15,11]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,11]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_229 ([]++tail)
  · exact hi3_empty_232 ([11]++tail)

#print axioms hi3_empty_233

theorem hi3_empty_234 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 0 5
    [] (fun _ => False) hi3_step_144 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_234

theorem hi3_empty_235 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_145 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_235

theorem hi3_empty_236 (tail : List Nat) :
    PrefixPortCover ([15,11]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_235 ([]++tail)

#print axioms hi3_empty_236

theorem hi3_empty_237 (tail : List Nat) :
    PrefixPortCover ([10,15,11]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([11]++tail)
  · exact hi3_empty_236 ([]++tail)

#print axioms hi3_empty_237

theorem hi3_empty_238 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 0 4
    [] (fun _ => False) hi3_step_147 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_238

theorem hi3_empty_239 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 1 5
    [] (fun _ => False) hi3_step_148 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_239

theorem hi3_empty_240 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_238 ([]++tail)
  · exact hi3_empty_239 ([]++tail)

#print axioms hi3_empty_240

theorem hi3_empty_241 (tail : List Nat) :
    PrefixPortCover ([15,10,15,11]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,11]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_237 ([]++tail)
  · exact hi3_empty_240 ([11]++tail)

#print axioms hi3_empty_241

theorem hi3_empty_242 (tail : List Nat) :
    PrefixPortCover ([1,15,10,15,11]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,15,11]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_233 ([]++tail)
  · exact hi3_empty_241 ([]++tail)

#print axioms hi3_empty_242

theorem hi3_empty_243 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,15,11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,15,11]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_242 ([]++tail)
  · exact hi3_empty_12 ([15,10,15,11]++tail)

#print axioms hi3_empty_243

theorem hi3_empty_244 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 1 0
    [] (fun _ => False) hi3_step_149 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_244

theorem hi3_empty_245 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 1 0
    [] (fun _ => False) hi3_step_150 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_245

theorem hi3_empty_246 (tail : List Nat) :
    PrefixPortCover ([15,15]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15]++tail) [] 1 0 0 1 6
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_141 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_244 ([]++tail)
  · exact hi3_empty_245 ([]++tail)

#print axioms hi3_empty_246

theorem hi3_empty_247 (tail : List Nat) :
    PrefixPortCover ([10,15,15]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,15]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_225 ([15]++tail)
  · exact hi3_empty_246 ([]++tail)

#print axioms hi3_empty_247

theorem hi3_empty_248 (tail : List Nat) :
    PrefixPortCover ([15,10,15,15]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,15]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_247 ([]++tail)
  · exact hi3_empty_232 ([15]++tail)

#print axioms hi3_empty_248

theorem hi3_empty_249 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 0
    [] (fun _ => False) hi3_step_151 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_249

theorem hi3_empty_250 (tail : List Nat) :
    PrefixPortCover ([15,15]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([15]++tail) [] 0 0 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_146 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_249 ([]++tail)

#print axioms hi3_empty_250

theorem hi3_empty_251 (tail : List Nat) :
    PrefixPortCover ([10,15,15]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,15]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_234 ([15]++tail)
  · exact hi3_empty_250 ([]++tail)

#print axioms hi3_empty_251

theorem hi3_empty_252 (tail : List Nat) :
    PrefixPortCover ([15,10,15,15]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,15,15]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_251 ([]++tail)
  · exact hi3_empty_240 ([15]++tail)

#print axioms hi3_empty_252

theorem hi3_empty_253 (tail : List Nat) :
    PrefixPortCover ([1,15,10,15,15]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,15,15]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_248 ([]++tail)
  · exact hi3_empty_252 ([]++tail)

#print axioms hi3_empty_253

theorem hi3_empty_254 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,15,15]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,15,15]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_253 ([]++tail)
  · exact hi3_empty_12 ([15,10,15,15]++tail)

#print axioms hi3_empty_254

theorem hi3_empty_255 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 1 0 5
    [] (fun _ => False) hi3_step_152 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_255

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
