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

theorem hi3_empty_768 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 0 0
    [] (fun _ => False) hi3_step_360 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_768

theorem hi3_empty_769 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 0 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 0 1 0 1 1
    [] (fun _ => False) hi3_step_361 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_769

theorem hi3_empty_770 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 0 0 1 1
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_362 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_768 ([]++tail)
  · exact hi3_empty_769 ([]++tail)

#print axioms hi3_empty_770

theorem hi3_empty_771 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_767 ([]++tail)
  · exact hi3_empty_770 ([14]++tail)

#print axioms hi3_empty_771

theorem hi3_empty_772 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 0 0
    [] (fun _ => False) hi3_step_364 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_772

theorem hi3_empty_773 (tail : List Nat) :
    PrefixPortCover ([11]++tail) [] 1 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([]++tail) [] 1 1 0 1 1
    [] (fun _ => False) hi3_step_365 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_773

theorem hi3_empty_774 (tail : List Nat) :
    PrefixPortCover ([1,11]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11]++tail) [] 0 1 1 1 0
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_366 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_772 ([]++tail)
  · exact hi3_empty_773 ([]++tail)

#print axioms hi3_empty_774

theorem hi3_empty_775 (tail : List Nat) :
    PrefixPortCover ([6,1,11]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_774 ([]++tail)

#print axioms hi3_empty_775

theorem hi3_empty_776 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_771 ([]++tail)
  · exact hi3_empty_775 ([14]++tail)

#print axioms hi3_empty_776

theorem hi3_empty_777 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,1,11,14]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_776 ([]++tail)

#print axioms hi3_empty_777

theorem hi3_empty_778 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,1,11,14]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,1,11,14]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,1,11,14]++tail)
  · exact hi3_empty_777 ([]++tail)

#print axioms hi3_empty_778

theorem hi3_empty_779 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,1,11,14]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_778 ([]++tail)
  · exact hi3_empty_332 ([5,6,1,11,14]++tail)

#print axioms hi3_empty_779

theorem hi3_empty_780 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 0 1 1 2
    [(9,1,1),(14,1,1)] (fun _ => False) hi3_step_359 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_317 ([]++tail)
  · exact hi3_empty_318 ([]++tail)

#print axioms hi3_empty_780

theorem hi3_empty_781 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_763 ([18]++tail)
  · exact hi3_empty_780 ([]++tail)

#print axioms hi3_empty_781

theorem hi3_empty_782 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_781 ([]++tail)
  · exact hi3_empty_770 ([18]++tail)

#print axioms hi3_empty_782

theorem hi3_empty_783 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_782 ([]++tail)
  · exact hi3_empty_775 ([18]++tail)

#print axioms hi3_empty_783

theorem hi3_empty_784 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,1,11,18]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_783 ([]++tail)

#print axioms hi3_empty_784

theorem hi3_empty_785 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,1,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,1,11,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,1,11,18]++tail)
  · exact hi3_empty_784 ([]++tail)

#print axioms hi3_empty_785

theorem hi3_empty_786 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,1,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_785 ([]++tail)
  · exact hi3_empty_332 ([5,6,1,11,18]++tail)

#print axioms hi3_empty_786

theorem hi3_empty_787 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_368 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_787

theorem hi3_empty_788 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_369 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_788

theorem hi3_empty_789 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_787 ([]++tail)
  · exact hi3_empty_788 ([]++tail)

#print axioms hi3_empty_789

theorem hi3_empty_790 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 0 0
    [] (fun _ => False) hi3_step_370 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_790

theorem hi3_empty_791 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 1 0 1 1
    [] (fun _ => False) hi3_step_371 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_791

theorem hi3_empty_792 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 0 0 1 1
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_362 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_790 ([]++tail)
  · exact hi3_empty_791 ([]++tail)

#print axioms hi3_empty_792

theorem hi3_empty_793 (tail : List Nat) :
    PrefixPortCover ([6,1,16]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,16]++tail) [] 0 1 0 0 5
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_363 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_789 ([]++tail)
  · exact hi3_empty_792 ([]++tail)

#print axioms hi3_empty_793

theorem hi3_empty_794 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 0 0 0
    [] (fun _ => False) hi3_step_372 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_794

theorem hi3_empty_795 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 1 1 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 1 1 0 1 1
    [] (fun _ => False) hi3_step_373 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_795

theorem hi3_empty_796 (tail : List Nat) :
    PrefixPortCover ([1,16]++tail) [] 0 1 1 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([16]++tail) [] 0 1 1 1 0
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_366 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_794 ([]++tail)
  · exact hi3_empty_795 ([]++tail)

#print axioms hi3_empty_796

theorem hi3_empty_797 (tail : List Nat) :
    PrefixPortCover ([6,1,16]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,16]++tail) [] 0 1 0 1 6
    [(4,1,1)] (fun _ => False) hi3_step_367 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_796 ([]++tail)

#print axioms hi3_empty_797

theorem hi3_empty_798 (tail : List Nat) :
    PrefixPortCover ([5,6,1,16]++tail) [] 1 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,16]++tail) [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_169 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_793 ([]++tail)
  · exact hi3_empty_797 ([]++tail)

#print axioms hi3_empty_798

theorem hi3_empty_799 (tail : List Nat) :
    PrefixPortCover ([15,5,6,1,16]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,1,16]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_798 ([]++tail)

#print axioms hi3_empty_799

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

theorem hi3_empty_808 (tail : List Nat) :
    PrefixPortCover ([15,5,6,6,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([5,6,6,1]++tail) [] 1 0 1 1 6
    [(14,0,1)] (fun _ => False) hi3_step_154 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_807 ([]++tail)

#print axioms hi3_empty_808

theorem hi3_empty_809 (tail : List Nat) :
    PrefixPortCover ([11,15,5,6,6,1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([15,5,6,6,1]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_255 ([5,6,6,1]++tail)
  · exact hi3_empty_808 ([]++tail)

#print axioms hi3_empty_809

theorem hi3_empty_810 (tail : List Nat) :
    PrefixPortCover ([5,11,15,5,6,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,15,5,6,6,1]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_809 ([]++tail)
  · exact hi3_empty_332 ([5,6,6,1]++tail)

#print axioms hi3_empty_810

theorem hi3_empty_811 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 0 5
    [] (fun _ => False) hi3_step_377 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_811

theorem hi3_empty_812 (tail : List Nat) :
    PrefixPortCover ([16]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 16 ([]++tail) [] 0 0 1 1 6
    [] (fun _ => False) hi3_step_378 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_812

theorem hi3_empty_813 (tail : List Nat) :
    PrefixPortCover ([5,16]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([16]++tail) [] 0 0 0 0 0
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_277 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_811 ([]++tail)
  · exact hi3_empty_812 ([]++tail)

#print axioms hi3_empty_813

theorem hi3_empty_814 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 1 0 2
    [] (fun _ => False) hi3_step_388 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_814

theorem hi3_empty_815 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 1 1 3
    [] (fun _ => False) hi3_step_389 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_815

theorem hi3_empty_816 (tail : List Nat) :
    PrefixPortCover ([6,12]++tail) [] 1 0 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([12]++tail) [] 1 0 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_390 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_814 ([]++tail)
  · exact hi3_empty_815 ([]++tail)

#print axioms hi3_empty_816

theorem hi3_empty_817 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 1 1 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 1 1 1 0 2
    [] (fun _ => False) hi3_step_396 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_817

theorem hi3_empty_818 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 0 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 0 1 1 4
    [] (fun _ => False) hi3_step_401 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_818

theorem hi3_empty_819 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 0 1 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 0 1 0 0 2
    [] (fun _ => False) hi3_step_403 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_819

theorem hi3_empty_820 (tail : List Nat) :
    PrefixPortCover ([12]++tail) [] 1 1 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 12 ([]++tail) [] 1 1 0 0 2
    [] (fun _ => False) hi3_step_410 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_820

theorem hi3_empty_821 (tail : List Nat) :
    PrefixPortCover ([6,12]++tail) [] 1 1 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([12]++tail) [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_405 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_814 ([]++tail)
  · exact hi3_empty_815 ([]++tail)

#print axioms hi3_empty_821

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
