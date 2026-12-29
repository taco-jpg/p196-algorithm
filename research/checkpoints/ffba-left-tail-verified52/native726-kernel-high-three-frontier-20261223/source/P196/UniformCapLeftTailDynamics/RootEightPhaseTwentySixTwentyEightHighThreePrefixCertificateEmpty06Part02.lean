import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06Part01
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


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
