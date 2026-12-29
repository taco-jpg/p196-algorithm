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

theorem hi3_empty_576 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_199 ([]++tail)
  · exact hi3_empty_200 ([]++tail)

#print axioms hi3_empty_576

theorem hi3_empty_577 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_202 ([]++tail)
  · exact hi3_empty_203 ([11,14]++tail)

#print axioms hi3_empty_577

theorem hi3_empty_578 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_576 ([11,14]++tail)
  · exact hi3_empty_577 ([]++tail)

#print axioms hi3_empty_578

theorem hi3_empty_579 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 0 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 0 1 0 0 4
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_164 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_192 ([]++tail)
  · exact hi3_empty_193 ([]++tail)

#print axioms hi3_empty_579

theorem hi3_empty_580 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_195 ([]++tail)
  · exact hi3_empty_196 ([11,14]++tail)

#print axioms hi3_empty_580

theorem hi3_empty_581 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_579 ([11,14]++tail)
  · exact hi3_empty_580 ([]++tail)

#print axioms hi3_empty_581

theorem hi3_empty_582 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_578 ([]++tail)
  · exact hi3_empty_581 ([]++tail)

#print axioms hi3_empty_582

theorem hi3_empty_583 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 0 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_172 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_184 ([]++tail)
  · exact hi3_empty_185 ([]++tail)

#print axioms hi3_empty_583


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
