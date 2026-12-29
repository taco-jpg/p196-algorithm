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


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
