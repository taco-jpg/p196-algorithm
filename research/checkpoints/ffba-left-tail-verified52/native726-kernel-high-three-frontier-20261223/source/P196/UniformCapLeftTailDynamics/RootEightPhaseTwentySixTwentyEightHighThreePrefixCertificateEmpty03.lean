import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03Part07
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

theorem hi3_empty_184 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 1 0 6
    [] (fun _ => False) hi3_step_126 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_184

theorem hi3_empty_185 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 0 1 1 7
    [] (fun _ => False) hi3_step_127 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_185

theorem hi3_empty_186 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_101 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_184 ([]++tail)
  · exact hi3_empty_185 ([]++tail)

#print axioms hi3_empty_186

theorem hi3_empty_187 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_128 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_35 ([]++tail)
  · exact hi3_empty_38 ([]++tail)

#print axioms hi3_empty_187

theorem hi3_empty_188 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 1 1 0 1 6
    [] (fun _ => False) hi3_step_129 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_188

theorem hi3_empty_189 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_187 ([]++tail)
  · exact hi3_empty_188 ([11,14]++tail)

#print axioms hi3_empty_189

theorem hi3_empty_190 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,14]++tail)
  · exact hi3_empty_189 ([]++tail)

#print axioms hi3_empty_190

theorem hi3_empty_191 (tail : List Nat) :
    PrefixPortCover ([15,10,11,5,11,14]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,5,11,14]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_183 ([]++tail)
  · exact hi3_empty_190 ([]++tail)

#print axioms hi3_empty_191

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
