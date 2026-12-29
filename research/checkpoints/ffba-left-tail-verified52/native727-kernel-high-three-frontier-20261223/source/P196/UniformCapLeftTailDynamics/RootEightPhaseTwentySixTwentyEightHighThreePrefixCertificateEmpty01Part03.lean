import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01Part02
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

theorem hi3_empty_16 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_14 ([]++tail)
  · exact hi3_empty_15 ([]++tail)

#print axioms hi3_empty_16

theorem hi3_empty_17 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 3
    [] (fun _ => False) hi3_step_17 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_17

theorem hi3_empty_18 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 4
    [] (fun _ => False) hi3_step_18 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_18

theorem hi3_empty_19 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_17 ([]++tail)
  · exact hi3_empty_18 ([]++tail)

#print axioms hi3_empty_19

theorem hi3_empty_20 (tail : List Nat) :
    PrefixPortCover ([11,5,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,1]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_16 ([]++tail)
  · exact hi3_empty_19 ([]++tail)

#print axioms hi3_empty_20

theorem hi3_empty_21 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 4
    [] (fun _ => False) hi3_step_20 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_21

theorem hi3_empty_22 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 5
    [] (fun _ => False) hi3_step_21 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_22

theorem hi3_empty_23 (tail : List Nat) :
    PrefixPortCover ([5,1]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([1]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_21 ([]++tail)
  · exact hi3_empty_22 ([]++tail)

#print axioms hi3_empty_23


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
