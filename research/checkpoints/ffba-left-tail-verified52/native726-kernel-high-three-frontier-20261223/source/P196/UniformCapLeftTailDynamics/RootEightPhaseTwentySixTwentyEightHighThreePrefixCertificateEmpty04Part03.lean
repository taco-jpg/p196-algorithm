import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04Part02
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
This successor caps each source at eight unchanged empty-cover bodies.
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


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
