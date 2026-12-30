import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty11Part04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps08
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps11
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps12
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps14
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps15
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty05
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty06
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty07
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty10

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

theorem hi3_empty_672 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,15,11]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,15,11]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_661 ([]++tail)
  · exact hi3_empty_671 ([]++tail)

#print axioms hi3_empty_672

theorem hi3_empty_673 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 0 4
    [] (fun _ => False) hi3_step_333 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_673

theorem hi3_empty_674 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 0 1 1 5
    [] (fun _ => False) hi3_step_334 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_674

theorem hi3_empty_675 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_673 ([]++tail)
  · exact hi3_empty_674 ([]++tail)

#print axioms hi3_empty_675

theorem hi3_empty_676 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 0 3
    [] (fun _ => False) hi3_step_335 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_676

theorem hi3_empty_677 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 0 1 4
    [] (fun _ => False) hi3_step_336 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_677

theorem hi3_empty_678 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_676 ([]++tail)
  · exact hi3_empty_677 ([]++tail)

#print axioms hi3_empty_678

theorem hi3_empty_679 (tail : List Nat) :
    PrefixPortCover ([11,10,15]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,15]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_675 ([]++tail)
  · exact hi3_empty_678 ([]++tail)

#print axioms hi3_empty_679


end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
