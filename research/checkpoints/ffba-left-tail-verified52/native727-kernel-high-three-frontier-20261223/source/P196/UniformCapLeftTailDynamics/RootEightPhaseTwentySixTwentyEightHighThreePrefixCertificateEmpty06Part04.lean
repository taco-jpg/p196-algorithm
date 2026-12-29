import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06Part03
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


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
