import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03Part05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02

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

theorem hi3_empty_168 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 7
    [] (fun _ => False) hi3_step_115 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_168

theorem hi3_empty_169 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_116 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_167 ([]++tail)
  · exact hi3_empty_168 ([]++tail)

#print axioms hi3_empty_169

theorem hi3_empty_170 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_117 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_170

theorem hi3_empty_171 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 6
    [] (fun _ => False) hi3_step_118 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_171

theorem hi3_empty_172 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_119 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_170 ([]++tail)
  · exact hi3_empty_171 ([]++tail)

#print axioms hi3_empty_172

theorem hi3_empty_173 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 0 1 6
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_120 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_169 ([]++tail)
  · exact hi3_empty_172 ([]++tail)

#print axioms hi3_empty_173

theorem hi3_empty_174 (tail : List Nat) :
    PrefixPortCover ([15,10,11,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,1]++tail) [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_121 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_166 ([]++tail)
  · exact hi3_empty_173 ([]++tail)

#print axioms hi3_empty_174

theorem hi3_empty_175 (tail : List Nat) :
    PrefixPortCover ([1,15,10,11,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15,10,11,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_159 ([]++tail)
  · exact hi3_empty_174 ([]++tail)

#print axioms hi3_empty_175


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
