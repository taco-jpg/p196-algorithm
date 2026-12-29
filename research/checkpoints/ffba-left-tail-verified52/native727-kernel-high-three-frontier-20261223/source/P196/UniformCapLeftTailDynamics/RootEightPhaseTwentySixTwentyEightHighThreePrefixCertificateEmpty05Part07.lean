import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05Part06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04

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

theorem hi3_empty_304 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_177 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_304

theorem hi3_empty_305 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_178 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_305

theorem hi3_empty_306 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_304 ([]++tail)
  · exact hi3_empty_305 ([]++tail)

#print axioms hi3_empty_306

theorem hi3_empty_307 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_180 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_307

theorem hi3_empty_308 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_181 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_308

theorem hi3_empty_309 (tail : List Nat) :
    PrefixPortCover ([11,4]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([4]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_307 ([]++tail)
  · exact hi3_empty_308 ([]++tail)

#print axioms hi3_empty_309

theorem hi3_empty_310 (tail : List Nat) :
    PrefixPortCover ([11,11,4]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([11,4]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_306 ([]++tail)
  · exact hi3_empty_309 ([]++tail)

#print axioms hi3_empty_310

theorem hi3_empty_311 (tail : List Nat) :
    PrefixPortCover ([5,11,11,4]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,11,4]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_303 ([]++tail)
  · exact hi3_empty_310 ([]++tail)

#print axioms hi3_empty_311


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
