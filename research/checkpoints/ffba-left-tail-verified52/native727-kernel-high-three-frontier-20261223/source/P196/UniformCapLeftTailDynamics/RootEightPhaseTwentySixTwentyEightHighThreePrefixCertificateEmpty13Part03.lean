import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13Part02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps16
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps17
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps18
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty12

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

theorem hi3_empty_784 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,1,11,18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_783 ([]++tail)

#print axioms hi3_empty_784

theorem hi3_empty_785 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,1,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,1,11,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,1,11,18]++tail)
  · exact hi3_empty_784 ([]++tail)

#print axioms hi3_empty_785

theorem hi3_empty_786 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,1,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_785 ([]++tail)
  · exact hi3_empty_332 ([5,6,1,11,18]++tail)

#print axioms hi3_empty_786

theorem hi3_empty_787 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_368 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_787

theorem hi3_empty_788 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_369 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_788

theorem hi3_empty_789 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_787 ([]++tail)
  · exact hi3_empty_788 ([]++tail)

#print axioms hi3_empty_789

theorem hi3_empty_790 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 0 0
    [] (fun _ => False) hi3_step_370 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_790

theorem hi3_empty_791 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 1 1
    [] (fun _ => False) hi3_step_371 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_791


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
