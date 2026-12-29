import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateCore
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps01
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps02
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps03
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateSteps04
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySixTwentyEightHighThreePrefixCertificateEmpty01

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

theorem hi3_empty_64 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_55 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_64

theorem hi3_empty_65 (tail : List Nat) :
    PrefixPortCover ([14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 14 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_56 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_65

theorem hi3_empty_66 (tail : List Nat) :
    PrefixPortCover ([11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([14]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_64 ([]++tail)
  · exact hi3_empty_65 ([]++tail)

#print axioms hi3_empty_66

theorem hi3_empty_67 (tail : List Nat) :
    PrefixPortCover ([1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_48 ([]++tail)
  · exact hi3_empty_66 ([]++tail)

#print axioms hi3_empty_67

theorem hi3_empty_68 (tail : List Nat) :
    PrefixPortCover ([6,1,11,14]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,14]++tail) [] 0 1 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_57 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_67 ([]++tail)
  · exact hi3_empty_12 ([11,14]++tail)

#print axioms hi3_empty_68

theorem hi3_empty_69 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,14]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,14]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_63 ([11,14]++tail)
  · exact hi3_empty_68 ([]++tail)

#print axioms hi3_empty_69

theorem hi3_empty_70 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,14]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,14]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_60 ([]++tail)
  · exact hi3_empty_69 ([]++tail)

#print axioms hi3_empty_70

theorem hi3_empty_71 (tail : List Nat) :
    PrefixPortCover ([1,11,5,6,1,11,14]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,6,1,11,14]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_53 ([]++tail)
  · exact hi3_empty_70 ([]++tail)

#print axioms hi3_empty_71

theorem hi3_empty_72 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,6,1,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,6,1,11,14]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_71 ([]++tail)
  · exact hi3_empty_12 ([11,5,6,1,11,14]++tail)

#print axioms hi3_empty_72

theorem hi3_empty_73 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 0 1
    [] (fun _ => False) hi3_step_58 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_73

theorem hi3_empty_74 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 1 1 2
    [] (fun _ => False) hi3_step_59 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_74

theorem hi3_empty_75 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 1 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_31 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_73 ([]++tail)
  · exact hi3_empty_74 ([]++tail)

#print axioms hi3_empty_75

theorem hi3_empty_76 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 0 1
    [] (fun _ => False) hi3_step_60 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_76

theorem hi3_empty_77 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 0 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 0 0 0 1 2
    [] (fun _ => False) hi3_step_61 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_77

theorem hi3_empty_78 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 1 1 0 0 9
    [(0,0,0),(0,0,1)] (fun _ => False) hi3_step_34 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_76 ([]++tail)
  · exact hi3_empty_77 ([]++tail)

#print axioms hi3_empty_78

theorem hi3_empty_79 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_75 ([]++tail)
  · exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_79

theorem hi3_empty_80 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_79 ([]++tail)
  · exact hi3_empty_40 ([11,18]++tail)

#print axioms hi3_empty_80

theorem hi3_empty_81 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_32 ([11,18]++tail)
  · exact hi3_empty_80 ([]++tail)

#print axioms hi3_empty_81

theorem hi3_empty_82 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 0 1
    [] (fun _ => False) hi3_step_62 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_82

theorem hi3_empty_83 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 1 1 2
    [] (fun _ => False) hi3_step_63 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_83

theorem hi3_empty_84 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_82 ([]++tail)
  · exact hi3_empty_83 ([]++tail)

#print axioms hi3_empty_84

theorem hi3_empty_85 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) hi3_step_43 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_84 ([]++tail)

#print axioms hi3_empty_85

theorem hi3_empty_86 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_85 ([]++tail)
  · exact hi3_empty_50 ([11,18]++tail)

#print axioms hi3_empty_86

theorem hi3_empty_87 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_45 ([11,18]++tail)
  · exact hi3_empty_86 ([]++tail)

#print axioms hi3_empty_87

theorem hi3_empty_88 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,18]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,18]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_81 ([]++tail)
  · exact hi3_empty_87 ([]++tail)

#print axioms hi3_empty_88

theorem hi3_empty_89 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_78 ([]++tail)

#print axioms hi3_empty_89

theorem hi3_empty_90 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_89 ([]++tail)
  · exact hi3_empty_58 ([11,18]++tail)

#print axioms hi3_empty_90

theorem hi3_empty_91 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_56 ([11,18]++tail)
  · exact hi3_empty_90 ([]++tail)

#print axioms hi3_empty_91

theorem hi3_empty_92 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 0 0 1
    [] (fun _ => False) hi3_step_64 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_92

theorem hi3_empty_93 (tail : List Nat) :
    PrefixPortCover ([18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 18 ([]++tail) [] 1 0 0 1 2
    [] (fun _ => False) hi3_step_65 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_93

theorem hi3_empty_94 (tail : List Nat) :
    PrefixPortCover ([11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([18]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_92 ([]++tail)
  · exact hi3_empty_93 ([]++tail)

#print axioms hi3_empty_94

theorem hi3_empty_95 (tail : List Nat) :
    PrefixPortCover ([1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_84 ([]++tail)
  · exact hi3_empty_94 ([]++tail)

#print axioms hi3_empty_95

theorem hi3_empty_96 (tail : List Nat) :
    PrefixPortCover ([6,1,11,18]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1,11,18]++tail) [] 0 1 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_57 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_95 ([]++tail)
  · exact hi3_empty_12 ([11,18]++tail)

#print axioms hi3_empty_96

theorem hi3_empty_97 (tail : List Nat) :
    PrefixPortCover ([5,6,1,11,18]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,1,11,18]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_63 ([11,18]++tail)
  · exact hi3_empty_96 ([]++tail)

#print axioms hi3_empty_97

theorem hi3_empty_98 (tail : List Nat) :
    PrefixPortCover ([11,5,6,1,11,18]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,1,11,18]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_91 ([]++tail)
  · exact hi3_empty_97 ([]++tail)

#print axioms hi3_empty_98

theorem hi3_empty_99 (tail : List Nat) :
    PrefixPortCover ([1,11,5,6,1,11,18]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,6,1,11,18]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_88 ([]++tail)
  · exact hi3_empty_98 ([]++tail)

#print axioms hi3_empty_99

theorem hi3_empty_100 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,6,1,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,6,1,11,18]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_99 ([]++tail)
  · exact hi3_empty_12 ([11,5,6,1,11,18]++tail)

#print axioms hi3_empty_100

theorem hi3_empty_101 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 1 0 2
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_66 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_14 ([]++tail)
  · exact hi3_empty_15 ([]++tail)

#print axioms hi3_empty_101

theorem hi3_empty_102 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 1 1 3
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_67 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_17 ([]++tail)
  · exact hi3_empty_18 ([]++tail)

#print axioms hi3_empty_102

theorem hi3_empty_103 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 0 1 0 4
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_28 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_101 ([]++tail)
  · exact hi3_empty_102 ([]++tail)

#print axioms hi3_empty_103

theorem hi3_empty_104 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_68 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_21 ([]++tail)
  · exact hi3_empty_22 ([]++tail)

#print axioms hi3_empty_104

theorem hi3_empty_105 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_69 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_24 ([]++tail)
  · exact hi3_empty_25 ([]++tail)

#print axioms hi3_empty_105

theorem hi3_empty_106 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 0 1 1 5
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_37 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_104 ([]++tail)
  · exact hi3_empty_105 ([]++tail)

#print axioms hi3_empty_106

theorem hi3_empty_107 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_16 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_103 ([]++tail)
  · exact hi3_empty_106 ([]++tail)

#print axioms hi3_empty_107

theorem hi3_empty_108 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 4
    [] (fun _ => False) hi3_step_70 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_108

theorem hi3_empty_109 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 1 5
    [] (fun _ => False) hi3_step_71 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_109

theorem hi3_empty_110 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 0 2
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_72 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_108 ([]++tail)
  · exact hi3_empty_109 ([]++tail)

#print axioms hi3_empty_110

theorem hi3_empty_111 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 0 3
    [] (fun _ => False) hi3_step_73 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_111

theorem hi3_empty_112 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 1 1 4
    [] (fun _ => False) hi3_step_74 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_112

theorem hi3_empty_113 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 1 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 1 1 3
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_75 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_111 ([]++tail)
  · exact hi3_empty_112 ([]++tail)

#print axioms hi3_empty_113

theorem hi3_empty_114 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 1 0 0 3
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_40 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_110 ([]++tail)
  · exact hi3_empty_113 ([]++tail)

#print axioms hi3_empty_114

theorem hi3_empty_115 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 4
    [] (fun _ => False) hi3_step_76 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_115

theorem hi3_empty_116 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 5
    [] (fun _ => False) hi3_step_77 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_116

theorem hi3_empty_117 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 0 1
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_78 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_115 ([]++tail)
  · exact hi3_empty_116 ([]++tail)

#print axioms hi3_empty_117

theorem hi3_empty_118 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 0 3
    [] (fun _ => False) hi3_step_79 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_118

theorem hi3_empty_119 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 4
    [] (fun _ => False) hi3_step_80 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_119

theorem hi3_empty_120 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 0 1 2
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_81 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_118 ([]++tail)
  · exact hi3_empty_119 ([]++tail)

#print axioms hi3_empty_120

theorem hi3_empty_121 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 1 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 1 1 0 1 4
    [(5,0,0),(5,0,1)] (fun _ => False) hi3_step_45 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_117 ([]++tail)
  · exact hi3_empty_120 ([]++tail)

#print axioms hi3_empty_121

theorem hi3_empty_122 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_19 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_114 ([]++tail)
  · exact hi3_empty_121 ([]++tail)

#print axioms hi3_empty_122

theorem hi3_empty_123 (tail : List Nat) :
    PrefixPortCover ([11,5,6,6,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,6,1]++tail) [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_7 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_107 ([]++tail)
  · exact hi3_empty_122 ([]++tail)

#print axioms hi3_empty_123

theorem hi3_empty_124 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 0 0 2
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_82 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_21 ([]++tail)
  · exact hi3_empty_22 ([]++tail)

#print axioms hi3_empty_124

theorem hi3_empty_125 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 0 0 1 3
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_83 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_24 ([]++tail)
  · exact hi3_empty_25 ([]++tail)

#print axioms hi3_empty_125

theorem hi3_empty_126 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 0 1 0 4
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_48 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_124 ([]++tail)
  · exact hi3_empty_125 ([]++tail)

#print axioms hi3_empty_126

theorem hi3_empty_127 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 1 0 1
    [(11,1,0),(11,1,1)] (fun _ => False) hi3_step_84 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_14 ([]++tail)
  · exact hi3_empty_15 ([]++tail)

#print axioms hi3_empty_127

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
