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

theorem hi3_empty_64 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_55 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_64

theorem hi3_empty_65 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_56 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_65

theorem hi3_empty_66 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_64 ([]++tail)
  · exact hi3_empty_65 ([]++tail)

#print axioms hi3_empty_66

theorem hi3_empty_67 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_48 ([]++tail)
  · exact hi3_empty_66 ([]++tail)

#print axioms hi3_empty_67

theorem hi3_empty_68 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 1 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_57 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_67 ([]++tail)
  · exact hi3_empty_12 ([11,14]++tail)

#print axioms hi3_empty_68

theorem hi3_empty_69 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_63 ([11,14]++tail)
  · exact hi3_empty_68 ([]++tail)

#print axioms hi3_empty_69

theorem hi3_empty_70 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,14]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_60 ([]++tail)
  · exact hi3_empty_69 ([]++tail)

#print axioms hi3_empty_70

theorem hi3_empty_71 (tail : List Nat) :
    PrefixPortCover ([1,11,5,6,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,6,1,11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_53 ([]++tail)
  · exact hi3_empty_70 ([]++tail)

#print axioms hi3_empty_71


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
