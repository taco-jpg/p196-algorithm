import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07Part07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps09
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06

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

theorem hi3_empty_440 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 0
    [] (fun _ => False) hi3_step_233 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_440

theorem hi3_empty_441 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 0 1 0
    [] (fun _ => False) hi3_step_234 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_441

theorem hi3_empty_442 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 1 0 1 5
    [(4,0,1),(9,0,1)] (fun _ => False) hi3_step_211 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_440 ([]++tail)
  · exact hi3_empty_441 ([]++tail)

#print axioms hi3_empty_442

theorem hi3_empty_443 (tail : List Nat) :
    PrefixPortCover ([6,5,15]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([5,15]++tail) [] 0 0 1 1 2
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_203 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_362 ([15]++tail)
  · exact hi3_empty_442 ([]++tail)

#print axioms hi3_empty_443

theorem hi3_empty_444 (tail : List Nat) :
    PrefixPortCover ([1,6,5,15]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([6,5,15]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_439 ([]++tail)
  · exact hi3_empty_443 ([]++tail)

#print axioms hi3_empty_444

theorem hi3_empty_445 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_235 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_445

theorem hi3_empty_446 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_236 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_446

theorem hi3_empty_447 (tail : List Nat) :
    PrefixPortCover ([5,15]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([15]++tail) [] 1 0 0 0 4
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_215 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_445 ([]++tail)
  · exact hi3_empty_446 ([]++tail)

#print axioms hi3_empty_447

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
