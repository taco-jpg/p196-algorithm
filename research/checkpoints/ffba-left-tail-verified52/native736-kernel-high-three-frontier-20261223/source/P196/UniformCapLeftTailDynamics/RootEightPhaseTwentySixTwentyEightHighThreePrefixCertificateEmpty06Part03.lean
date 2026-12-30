import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06Part02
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


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
