import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10Part04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09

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

theorem hi3_empty_608 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_596 ([]++tail)
  · exact hi3_empty_607 ([]++tail)

#print axioms hi3_empty_608

theorem hi3_empty_609 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 9
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_302 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_609

theorem hi3_empty_610 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_303 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_43 ([]++tail)
  · exact hi3_empty_44 ([]++tail)

#print axioms hi3_empty_610

theorem hi3_empty_611 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_609 ([]++tail)
  · exact hi3_empty_610 ([]++tail)

#print axioms hi3_empty_611

theorem hi3_empty_612 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 8
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_305 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_612

theorem hi3_empty_613 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 0 0 9
    [] (fun _ => False) hi3_step_306 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_613

theorem hi3_empty_614 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([4]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_613 ([]++tail)

#print axioms hi3_empty_614

theorem hi3_empty_615 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 0 1 1 1 9
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_307 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_614 ([]++tail)
  · exact hi3_empty_58 ([4]++tail)

#print axioms hi3_empty_615


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
