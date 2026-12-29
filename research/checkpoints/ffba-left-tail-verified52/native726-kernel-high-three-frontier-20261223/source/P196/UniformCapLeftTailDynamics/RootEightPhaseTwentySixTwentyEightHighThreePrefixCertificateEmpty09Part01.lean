import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps10
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps13
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty08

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

theorem hi3_empty_512 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_163 ([]++tail)
  · exact hi3_empty_164 ([]++tail)

#print axioms hi3_empty_512

theorem hi3_empty_513 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_511 ([]++tail)
  · exact hi3_empty_512 ([]++tail)

#print axioms hi3_empty_513

theorem hi3_empty_514 (tail : List Nat) :
    PrefixPortCover ([10,10,11,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,1]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_510 ([]++tail)
  · exact hi3_empty_513 ([]++tail)

#print axioms hi3_empty_514

theorem hi3_empty_515 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_172 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_152 ([]++tail)
  · exact hi3_empty_153 ([]++tail)

#print axioms hi3_empty_515

theorem hi3_empty_516 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_155 ([]++tail)
  · exact hi3_empty_156 ([]++tail)

#print axioms hi3_empty_516

theorem hi3_empty_517 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_515 ([]++tail)
  · exact hi3_empty_516 ([]++tail)

#print axioms hi3_empty_517

theorem hi3_empty_518 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_145 ([]++tail)
  · exact hi3_empty_146 ([]++tail)

#print axioms hi3_empty_518

theorem hi3_empty_519 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_148 ([]++tail)
  · exact hi3_empty_149 ([]++tail)

#print axioms hi3_empty_519


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
