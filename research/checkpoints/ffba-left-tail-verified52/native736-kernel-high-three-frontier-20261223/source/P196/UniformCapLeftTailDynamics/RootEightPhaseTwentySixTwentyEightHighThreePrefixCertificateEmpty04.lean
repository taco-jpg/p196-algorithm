import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04Part07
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
