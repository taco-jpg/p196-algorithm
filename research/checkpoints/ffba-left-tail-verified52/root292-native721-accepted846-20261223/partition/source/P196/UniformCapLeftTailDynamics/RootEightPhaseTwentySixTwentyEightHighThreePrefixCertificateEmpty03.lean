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

theorem hi3_empty_128 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 1 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 1 1 1 1 2
    [(16,0,0),(16,0,1)] (fun _ => False) hi3_step_85 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_17 ([]++tail)
  · exact hi3_empty_18 ([]++tail)

#print axioms hi3_empty_128

theorem hi3_empty_129 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 0 1 1 5
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_51 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_127 ([]++tail)
  · exact hi3_empty_128 ([]++tail)

#print axioms hi3_empty_129

theorem hi3_empty_130 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_22 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_126 ([]++tail)
  · exact hi3_empty_129 ([]++tail)

#print axioms hi3_empty_130

theorem hi3_empty_131 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 0 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 0 2
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_86 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_115 ([]++tail)
  · exact hi3_empty_116 ([]++tail)

#print axioms hi3_empty_131

theorem hi3_empty_132 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 0 0 1 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 0 0 1 3
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_87 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_118 ([]++tail)
  · exact hi3_empty_119 ([]++tail)

#print axioms hi3_empty_132

theorem hi3_empty_133 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 0 3
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_54 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_131 ([]++tail)
  · exact hi3_empty_132 ([]++tail)

#print axioms hi3_empty_133

theorem hi3_empty_134 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 0 1
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_88 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_108 ([]++tail)
  · exact hi3_empty_109 ([]++tail)

#print axioms hi3_empty_134

theorem hi3_empty_135 (tail : List Nat) :
    PrefixPortCover ([6,1]++tail) [] 0 1 1 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([1]++tail) [] 0 1 1 1 2
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_89 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_111 ([]++tail)
  · exact hi3_empty_112 ([]++tail)

#print axioms hi3_empty_135

theorem hi3_empty_136 (tail : List Nat) :
    PrefixPortCover ([6,6,1]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 6 ([6,1]++tail) [] 0 1 0 1 4
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_57 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_134 ([]++tail)
  · exact hi3_empty_135 ([]++tail)

#print axioms hi3_empty_136

theorem hi3_empty_137 (tail : List Nat) :
    PrefixPortCover ([5,6,6,1]++tail) [] 1 0 0 1 2
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([6,6,1]++tail) [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_25 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_133 ([]++tail)
  · exact hi3_empty_136 ([]++tail)

#print axioms hi3_empty_137

theorem hi3_empty_138 (tail : List Nat) :
    PrefixPortCover ([11,5,6,6,1]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,6,6,1]++tail) [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_10 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_130 ([]++tail)
  · exact hi3_empty_137 ([]++tail)

#print axioms hi3_empty_138

theorem hi3_empty_139 (tail : List Nat) :
    PrefixPortCover ([1,11,5,6,6,1]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([11,5,6,6,1]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_123 ([]++tail)
  · exact hi3_empty_138 ([]++tail)

#print axioms hi3_empty_139

theorem hi3_empty_140 (tail : List Nat) :
    PrefixPortCover ([1,1,11,5,6,6,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,11,5,6,6,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_139 ([]++tail)
  · exact hi3_empty_12 ([11,5,6,6,1]++tail)

#print axioms hi3_empty_140

theorem hi3_empty_141 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 0 0
    [] (fun _ => False) hi3_step_90 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_141

theorem hi3_empty_142 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 0 0 1 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 0 0 1 1
    [] (fun _ => False) hi3_step_91 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_142

theorem hi3_empty_143 (tail : List Nat) :
    PrefixPortCover ([1,15]++tail) [] 0 0 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([15]++tail) [] 0 0 1 0 1
    [(10,0,0),(10,0,1)] (fun _ => False) hi3_step_2 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_141 ([]++tail)
  · exact hi3_empty_142 ([]++tail)

#print axioms hi3_empty_143

theorem hi3_empty_144 (tail : List Nat) :
    PrefixPortCover ([1,1,15]++tail) [] 0 0 0 0 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15]++tail) [] 0 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_4 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_143 ([]++tail)
  · exact hi3_empty_3 ([15]++tail)

#print axioms hi3_empty_144

theorem hi3_empty_145 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_92 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_145

theorem hi3_empty_146 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_93 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_146

theorem hi3_empty_147 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_145 ([]++tail)
  · exact hi3_empty_146 ([]++tail)

#print axioms hi3_empty_147

theorem hi3_empty_148 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 0 5
    [] (fun _ => False) hi3_step_95 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_148

theorem hi3_empty_149 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_96 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_149

theorem hi3_empty_150 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_148 ([]++tail)
  · exact hi3_empty_149 ([]++tail)

#print axioms hi3_empty_150

theorem hi3_empty_151 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_147 ([]++tail)
  · exact hi3_empty_150 ([]++tail)

#print axioms hi3_empty_151

theorem hi3_empty_152 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 0 6
    [] (fun _ => False) hi3_step_99 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_152

theorem hi3_empty_153 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 1 1 7
    [] (fun _ => False) hi3_step_100 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_153

theorem hi3_empty_154 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_101 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_152 ([]++tail)
  · exact hi3_empty_153 ([]++tail)

#print axioms hi3_empty_154

theorem hi3_empty_155 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 0 5
    [] (fun _ => False) hi3_step_102 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_155

theorem hi3_empty_156 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 1 0 1 6
    [] (fun _ => False) hi3_step_103 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_156

theorem hi3_empty_157 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_104 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_155 ([]++tail)
  · exact hi3_empty_156 ([]++tail)

#print axioms hi3_empty_157

theorem hi3_empty_158 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_154 ([]++tail)
  · exact hi3_empty_157 ([]++tail)

#print axioms hi3_empty_158

theorem hi3_empty_159 (tail : List Nat) :
    PrefixPortCover ([15,10,11,1]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([10,11,1]++tail) [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_106 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_151 ([]++tail)
  · exact hi3_empty_158 ([]++tail)

#print axioms hi3_empty_159

theorem hi3_empty_160 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 0 6
    [] (fun _ => False) hi3_step_107 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_160

theorem hi3_empty_161 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 0 0 1 7
    [] (fun _ => False) hi3_step_108 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_161

theorem hi3_empty_162 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 5
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_109 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_160 ([]++tail)
  · exact hi3_empty_161 ([]++tail)

#print axioms hi3_empty_162

theorem hi3_empty_163 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_110 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_163

theorem hi3_empty_164 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_111 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_164

theorem hi3_empty_165 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 1 6
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_112 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_163 ([]++tail)
  · exact hi3_empty_164 ([]++tail)

#print axioms hi3_empty_165

theorem hi3_empty_166 (tail : List Nat) :
    PrefixPortCover ([10,11,1]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,1]++tail) [] 1 0 0 0 5
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_113 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_162 ([]++tail)
  · exact hi3_empty_165 ([]++tail)

#print axioms hi3_empty_166

theorem hi3_empty_167 (tail : List Nat) :
    PrefixPortCover ([1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([]++tail) [] 1 0 0 0 6
    [] (fun _ => False) hi3_step_114 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_167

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

theorem hi3_empty_176 (tail : List Nat) :
    PrefixPortCover ([1,1,15,10,11,1]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([1,15,10,11,1]++tail) [] 0 0 0 1 0
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_13 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_175 ([]++tail)
  · exact hi3_empty_12 ([15,10,11,1]++tail)

#print axioms hi3_empty_176

theorem hi3_empty_177 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 0 6
    [] (fun _ => False) hi3_step_122 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_177

theorem hi3_empty_178 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 0 1 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 0 1 1 7
    [] (fun _ => False) hi3_step_123 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_178

theorem hi3_empty_179 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_94 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_177 ([]++tail)
  · exact hi3_empty_178 ([]++tail)

#print axioms hi3_empty_179

theorem hi3_empty_180 (tail : List Nat) :
    PrefixPortCover ([5,11,14]++tail) [] 0 1 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,14]++tail) [] 0 1 0 0 5
    [(4,1,0)] (fun _ => False) hi3_step_124 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_48 ([]++tail)

#print axioms hi3_empty_180

theorem hi3_empty_181 (tail : List Nat) :
    PrefixPortCover ([5]++tail) [] 0 1 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([]++tail) [] 0 1 0 1 6
    [] (fun _ => False) hi3_step_125 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_181

theorem hi3_empty_182 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_97 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_180 ([]++tail)
  · exact hi3_empty_181 ([11,14]++tail)

#print axioms hi3_empty_182

theorem hi3_empty_183 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,14]++tail)
  · exact hi3_empty_182 ([]++tail)

#print axioms hi3_empty_183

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
