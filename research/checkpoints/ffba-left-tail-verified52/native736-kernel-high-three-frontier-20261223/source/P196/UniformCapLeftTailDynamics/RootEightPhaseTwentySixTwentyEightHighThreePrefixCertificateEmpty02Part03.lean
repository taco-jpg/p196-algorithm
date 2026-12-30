import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02Part02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01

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

theorem hi3_empty_80 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_79 ([]++tail)
  · exact hi3_empty_40 ([11,18]++tail)

#print axioms hi3_empty_80

theorem hi3_empty_81 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_32 ([11,18]++tail)
  · exact hi3_empty_80 ([]++tail)

#print axioms hi3_empty_81

theorem hi3_empty_82 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_62 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_82

theorem hi3_empty_83 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_63 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_83

theorem hi3_empty_84 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_82 ([]++tail)
  · exact hi3_empty_83 ([]++tail)

#print axioms hi3_empty_84

theorem hi3_empty_85 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) hi3_step_43 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_84 ([]++tail)

#print axioms hi3_empty_85

theorem hi3_empty_86 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_85 ([]++tail)
  · exact hi3_empty_50 ([11,18]++tail)

#print axioms hi3_empty_86

theorem hi3_empty_87 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_45 ([11,18]++tail)
  · exact hi3_empty_86 ([]++tail)

#print axioms hi3_empty_87


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
