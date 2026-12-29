import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty13Part04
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

theorem hi3_empty_800 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,1,16]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,1,16]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,1,16]++tail)
  · exact hi3_empty_799 ([]++tail)

#print axioms hi3_empty_800

theorem hi3_empty_801 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,1,16]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,1,16]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_800 ([]++tail)
  · exact hi3_empty_332 ([5,6,1,16]++tail)

#print axioms hi3_empty_801

theorem hi3_empty_802 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 0 0
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_374 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_160 ([]++tail)
  · exact hi3_empty_161 ([]++tail)

#print axioms hi3_empty_802

theorem hi3_empty_803 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 1 1
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_375 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_163 ([]++tail)
  · exact hi3_empty_164 ([]++tail)

#print axioms hi3_empty_803

theorem hi3_empty_804 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_802 ([]++tail)
  · exact hi3_empty_803 ([]++tail)

#print axioms hi3_empty_804

theorem hi3_empty_805 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 1 0
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_376 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_170 ([]++tail)
  · exact hi3_empty_171 ([]++tail)

#print axioms hi3_empty_805

theorem hi3_empty_806 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_805 ([]++tail)

#print axioms hi3_empty_806

theorem hi3_empty_807 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_804 ([]++tail)
  · exact hi3_empty_806 ([]++tail)

#print axioms hi3_empty_807


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
