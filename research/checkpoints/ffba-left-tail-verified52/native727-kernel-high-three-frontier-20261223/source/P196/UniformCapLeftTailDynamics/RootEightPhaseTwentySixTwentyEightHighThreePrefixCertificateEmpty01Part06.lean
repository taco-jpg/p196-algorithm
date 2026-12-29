import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01Part05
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

theorem hi3_empty_40 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 2
    [] (fun _ => False) hi3_step_36 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_40

theorem hi3_empty_41 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_39 ([]++tail)
  · exact hi3_empty_40 ([11,14]++tail)

#print axioms hi3_empty_41

theorem hi3_empty_42 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_32 ([11,14]++tail)
  · exact hi3_empty_41 ([]++tail)

#print axioms hi3_empty_42

theorem hi3_empty_43 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 2
    [] (fun _ => False) hi3_step_38 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_43

theorem hi3_empty_44 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 3
    [] (fun _ => False) hi3_step_39 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_44

theorem hi3_empty_45 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 0 3
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_40 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_43 ([]++tail)
  · exact hi3_empty_44 ([]++tail)

#print axioms hi3_empty_45

theorem hi3_empty_46 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_41 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_46

theorem hi3_empty_47 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_42 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_47


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
