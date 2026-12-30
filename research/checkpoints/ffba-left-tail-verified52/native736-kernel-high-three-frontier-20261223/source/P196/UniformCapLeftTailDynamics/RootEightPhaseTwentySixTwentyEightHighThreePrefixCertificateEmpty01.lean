import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01Part07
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

theorem hi3_empty_56 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 4
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_48 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_56

theorem hi3_empty_57 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_57

theorem hi3_empty_58 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 2
    [] (fun _ => False) hi3_step_50 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_58

theorem hi3_empty_59 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_57 ([]++tail)
  · exact hi3_empty_58 ([11,14]++tail)

#print axioms hi3_empty_59

theorem hi3_empty_60 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_56 ([11,14]++tail)
  · exact hi3_empty_59 ([]++tail)

#print axioms hi3_empty_60

theorem hi3_empty_61 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 2
    [] (fun _ => False) hi3_step_52 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_61

theorem hi3_empty_62 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 3
    [] (fun _ => False) hi3_step_53 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_62

theorem hi3_empty_63 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 0 3
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_54 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_63

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
