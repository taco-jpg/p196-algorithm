import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01Part06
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

theorem hi3_empty_48 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_46 ([]++tail)
  · exact hi3_empty_47 ([]++tail)

#print axioms hi3_empty_48

theorem hi3_empty_49 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) hi3_step_43 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_48 ([]++tail)

#print axioms hi3_empty_49

theorem hi3_empty_50 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 2
    [] (fun _ => False) hi3_step_44 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_50

theorem hi3_empty_51 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_49 ([]++tail)
  · exact hi3_empty_50 ([11,14]++tail)

#print axioms hi3_empty_51

theorem hi3_empty_52 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_45 ([11,14]++tail)
  · exact hi3_empty_51 ([]++tail)

#print axioms hi3_empty_52

theorem hi3_empty_53 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,14]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_42 ([]++tail)
  · exact hi3_empty_52 ([]++tail)

#print axioms hi3_empty_53

theorem hi3_empty_54 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 2
    [] (fun _ => False) hi3_step_46 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_54

theorem hi3_empty_55 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 3
    [] (fun _ => False) hi3_step_47 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_55


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
