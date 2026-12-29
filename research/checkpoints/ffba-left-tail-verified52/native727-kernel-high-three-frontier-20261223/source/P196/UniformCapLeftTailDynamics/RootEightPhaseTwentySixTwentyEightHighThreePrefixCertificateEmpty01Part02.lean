import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01Part01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03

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

theorem hi3_empty_8 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_8 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_8

theorem hi3_empty_9 (tail : List Nat) :
    PrefixPortCover ([0]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 0 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_9 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_9

theorem hi3_empty_10 (tail : List Nat) :
    PrefixPortCover ([11,0]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([0]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_8 ([]++tail)
  · exact hi3_empty_9 ([]++tail)

#print axioms hi3_empty_10

theorem hi3_empty_11 (tail : List Nat) :
    PrefixPortCover ([1,11,0]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,0]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_7 ([]++tail)
  · exact hi3_empty_10 ([]++tail)

#print axioms hi3_empty_11

theorem hi3_empty_12 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 2
    [] (fun _ => False) hi3_step_12 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_12

theorem hi3_empty_13 (tail : List Nat) :
    PrefixPortCover ([1,1,11,0]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,0]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_11 ([]++tail)
  · exact hi3_empty_12 ([11,0]++tail)

#print axioms hi3_empty_13

theorem hi3_empty_14 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 4
    [] (fun _ => False) hi3_step_14 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_14

theorem hi3_empty_15 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 5
    [] (fun _ => False) hi3_step_15 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_15


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
