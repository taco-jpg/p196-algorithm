import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty09Part07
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

theorem hi3_empty_568 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11]++tail) [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_276 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_564 ([]++tail)
  · exact hi3_empty_567 ([]++tail)

#print axioms hi3_empty_568

theorem hi3_empty_569 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_561 ([]++tail)
  · exact hi3_empty_568 ([]++tail)

#print axioms hi3_empty_569

theorem hi3_empty_570 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_554 ([]++tail)
  · exact hi3_empty_569 ([]++tail)

#print axioms hi3_empty_570

theorem hi3_empty_571 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_198 ([]++tail)
  · exact hi3_empty_205 ([]++tail)

#print axioms hi3_empty_571

theorem hi3_empty_572 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,14]++tail)
  · exact hi3_empty_182 ([]++tail)

#print axioms hi3_empty_572

theorem hi3_empty_573 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,14]++tail)
  · exact hi3_empty_189 ([]++tail)

#print axioms hi3_empty_573

theorem hi3_empty_574 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_572 ([]++tail)
  · exact hi3_empty_573 ([]++tail)

#print axioms hi3_empty_574

theorem hi3_empty_575 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,14]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_571 ([]++tail)
  · exact hi3_empty_574 ([]++tail)

#print axioms hi3_empty_575

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
