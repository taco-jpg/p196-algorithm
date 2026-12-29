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

theorem hi3_empty_584 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_187 ([]++tail)
  · exact hi3_empty_188 ([11,14]++tail)

#print axioms hi3_empty_584

theorem hi3_empty_585 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_583 ([11,14]++tail)
  · exact hi3_empty_584 ([]++tail)

#print axioms hi3_empty_585

theorem hi3_empty_586 (tail : List Nat) :
    PrefixPortCover ([11,5]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5]++tail) [] 1 1 0 0 4
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_179 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_177 ([]++tail)
  · exact hi3_empty_178 ([]++tail)

#print axioms hi3_empty_586

theorem hi3_empty_587 (tail : List Nat) :
    PrefixPortCover ([11,5,11,14]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,14]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_180 ([]++tail)
  · exact hi3_empty_181 ([11,14]++tail)

#print axioms hi3_empty_587

theorem hi3_empty_588 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,14]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,14]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_586 ([11,14]++tail)
  · exact hi3_empty_587 ([]++tail)

#print axioms hi3_empty_588

theorem hi3_empty_589 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,14]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,14]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_585 ([]++tail)
  · exact hi3_empty_588 ([]++tail)

#print axioms hi3_empty_589

theorem hi3_empty_590 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,14]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,14]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_582 ([]++tail)
  · exact hi3_empty_589 ([]++tail)

#print axioms hi3_empty_590

theorem hi3_empty_591 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11,14]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11,14]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_575 ([]++tail)
  · exact hi3_empty_590 ([]++tail)

#print axioms hi3_empty_591

theorem hi3_empty_592 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 0 1 0 5
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_98 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_218 ([]++tail)
  · exact hi3_empty_221 ([]++tail)

#print axioms hi3_empty_592

theorem hi3_empty_593 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 1 1 0 4
    [(12,0,0),(12,0,1)] (fun _ => False) hi3_step_278 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_179 ([11,18]++tail)
  · exact hi3_empty_210 ([]++tail)

#print axioms hi3_empty_593

theorem hi3_empty_594 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 1 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 1 1 1 1 5
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_279 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_186 ([11,18]++tail)
  · exact hi3_empty_213 ([]++tail)

#print axioms hi3_empty_594

theorem hi3_empty_595 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 0 1 1 6
    [(16,1,0),(16,1,1)] (fun _ => False) hi3_step_105 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_593 ([]++tail)
  · exact hi3_empty_594 ([]++tail)

#print axioms hi3_empty_595

theorem hi3_empty_596 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,18]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,18]++tail) [] 0 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_176 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_592 ([]++tail)
  · exact hi3_empty_595 ([]++tail)

#print axioms hi3_empty_596

theorem hi3_empty_597 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 0 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_160 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_219 ([]++tail)
  · exact hi3_empty_203 ([11,18]++tail)

#print axioms hi3_empty_597

theorem hi3_empty_598 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 0 0 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 0 0 0 5
    [(2,1,0),(2,1,1)] (fun _ => False) hi3_step_280 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_576 ([11,18]++tail)
  · exact hi3_empty_597 ([]++tail)

#print axioms hi3_empty_598

theorem hi3_empty_599 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 0 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 0 1 0 1 5
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_167 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_216 ([]++tail)
  · exact hi3_empty_196 ([11,18]++tail)

#print axioms hi3_empty_599

theorem hi3_empty_600 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 0 0 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 0 0 1 6
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_281 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_579 ([11,18]++tail)
  · exact hi3_empty_599 ([]++tail)

#print axioms hi3_empty_600

theorem hi3_empty_601 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 1 0 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 1 0 0 4
    [(2,0,0),(2,0,1)] (fun _ => False) hi3_step_282 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_598 ([]++tail)
  · exact hi3_empty_600 ([]++tail)

#print axioms hi3_empty_601

theorem hi3_empty_602 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 0 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 0 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_175 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_212 ([]++tail)
  · exact hi3_empty_188 ([11,18]++tail)

#print axioms hi3_empty_602

theorem hi3_empty_603 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 1 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 1 1 0 4
    [(12,1,0),(12,1,1)] (fun _ => False) hi3_step_283 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_583 ([11,18]++tail)
  · exact hi3_empty_602 ([]++tail)

#print axioms hi3_empty_603

theorem hi3_empty_604 (tail : List Nat) :
    PrefixPortCover ([11,5,11,18]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([5,11,18]++tail) [] 1 1 0 1 5
    [(7,0,0),(7,0,1)] (fun _ => False) hi3_step_182 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_209 ([]++tail)
  · exact hi3_empty_181 ([11,18]++tail)

#print axioms hi3_empty_604

theorem hi3_empty_605 (tail : List Nat) :
    PrefixPortCover ([10,11,5,11,18]++tail) [] 0 1 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([11,5,11,18]++tail) [] 0 1 1 1 5
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_284 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_586 ([11,18]++tail)
  · exact hi3_empty_604 ([]++tail)

#print axioms hi3_empty_605

theorem hi3_empty_606 (tail : List Nat) :
    PrefixPortCover ([10,10,11,5,11,18]++tail) [] 1 1 0 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,11,5,11,18]++tail) [] 1 1 0 1 5
    [(6,1,0),(6,1,1)] (fun _ => False) hi3_step_285 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_603 ([]++tail)
  · exact hi3_empty_605 ([]++tail)

#print axioms hi3_empty_606

theorem hi3_empty_607 (tail : List Nat) :
    PrefixPortCover ([11,10,10,11,5,11,18]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,11,5,11,18]++tail) [] 0 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) hi3_step_183 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_601 ([]++tail)
  · exact hi3_empty_606 ([]++tail)

#print axioms hi3_empty_607

theorem hi3_empty_608 (tail : List Nat) :
    PrefixPortCover ([5,11,10,10,11,5,11,18]++tail) [] 0 0 0 1 0
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 5 ([11,10,10,11,5,11,18]++tail) [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_184 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_596 ([]++tail)
  · exact hi3_empty_607 ([]++tail)

#print axioms hi3_empty_608

theorem hi3_empty_609 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 0 0 9
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_302 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_609

theorem hi3_empty_610 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 0 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 0 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) hi3_step_303 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_43 ([]++tail)
  · exact hi3_empty_44 ([]++tail)

#print axioms hi3_empty_610

theorem hi3_empty_611 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 1 0 0 0 6
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_304 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_609 ([]++tail)
  · exact hi3_empty_610 ([]++tail)

#print axioms hi3_empty_611

theorem hi3_empty_612 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 1 0 8
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_305 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_612

theorem hi3_empty_613 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 0 0 9
    [] (fun _ => False) hi3_step_306 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_613

theorem hi3_empty_614 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 1 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([4]++tail) [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) hi3_step_49 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_613 ([]++tail)

#print axioms hi3_empty_614

theorem hi3_empty_615 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 0 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 0 1 1 1 9
    [(15,1,0),(15,1,1)] (fun _ => False) hi3_step_307 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_614 ([]++tail)
  · exact hi3_empty_58 ([4]++tail)

#print axioms hi3_empty_615

theorem hi3_empty_616 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 0 0 1 7
    [(8,1,0),(8,1,1)] (fun _ => False) hi3_step_308 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_612 ([4]++tail)
  · exact hi3_empty_615 ([]++tail)

#print axioms hi3_empty_616

theorem hi3_empty_617 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 0 1 0 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 0 1 0 4
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_249 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_611 ([4]++tail)
  · exact hi3_empty_616 ([]++tail)

#print axioms hi3_empty_617

theorem hi3_empty_618 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 1 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 1 1 1 0 5
    [] (fun _ => False) hi3_step_309 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_618

theorem hi3_empty_619 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 1 1 1 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 1 1 1 0 8
    [(10,1,0),(10,1,1)] (fun _ => False) hi3_step_310 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_30 ([]++tail)
  · exact hi3_empty_31 ([]++tail)

#print axioms hi3_empty_619

theorem hi3_empty_620 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 0 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 0 0 9
    [] (fun _ => False) hi3_step_311 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_620

theorem hi3_empty_621 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 1 1 0 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([4]++tail) [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) hi3_step_35 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_620 ([]++tail)
  · exact hi3_empty_613 ([]++tail)

#print axioms hi3_empty_621

theorem hi3_empty_622 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 1 1 1 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 1 1 1 1 9
    [(15,0,0),(15,0,1)] (fun _ => False) hi3_step_312 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_621 ([]++tail)
  · exact hi3_empty_40 ([4]++tail)

#print axioms hi3_empty_622

theorem hi3_empty_623 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 1 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 1 1 1 1 6
    [(18,1,0),(18,1,1)] (fun _ => False) hi3_step_313 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_619 ([4]++tail)
  · exact hi3_empty_622 ([]++tail)

#print axioms hi3_empty_623

theorem hi3_empty_624 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 0 1 1 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 0 1 1 5
    [(17,1,0),(17,1,1)] (fun _ => False) hi3_step_254 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_618 ([11,1,4]++tail)
  · exact hi3_empty_623 ([]++tail)

#print axioms hi3_empty_624

theorem hi3_empty_625 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun _ => False) hi3_step_255 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_617 ([]++tail)
  · exact hi3_empty_624 ([]++tail)

#print axioms hi3_empty_625

theorem hi3_empty_626 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 0 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 0 1 0 9
    [(11,0,0),(11,0,1)] (fun _ => False) hi3_step_314 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_54 ([]++tail)
  · exact hi3_empty_55 ([]++tail)

#print axioms hi3_empty_626

theorem hi3_empty_627 (tail : List Nat) :
    PrefixPortCover ([15,11,1]++tail) [] 0 0 0 0 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1]++tail) [] 0 0 0 0 6
    [(4,1,0)] (fun _ => False) hi3_step_315 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl
  exact hi3_empty_626 ([]++tail)

#print axioms hi3_empty_627

theorem hi3_empty_628 (tail : List Nat) :
    PrefixPortCover ([11,1]++tail) [] 0 1 0 0 8
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1]++tail) [] 0 1 0 0 8
    [(1,0,0),(1,0,1)] (fun _ => False) hi3_step_316 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_61 ([]++tail)
  · exact hi3_empty_62 ([]++tail)

#print axioms hi3_empty_628

theorem hi3_empty_629 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 0 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 0 1 1 0 9
    [] (fun _ => False) hi3_step_317 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_629

theorem hi3_empty_630 (tail : List Nat) :
    PrefixPortCover ([4]++tail) [] 1 1 1 0 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 4 ([]++tail) [] 1 1 1 0 9
    [] (fun _ => False) hi3_step_318 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_630

theorem hi3_empty_631 (tail : List Nat) :
    PrefixPortCover ([1,4]++tail) [] 0 1 1 0 1
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 1 ([4]++tail) [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) hi3_step_11 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_629 ([]++tail)
  · exact hi3_empty_630 ([]++tail)

#print axioms hi3_empty_631

theorem hi3_empty_632 (tail : List Nat) :
    PrefixPortCover ([11,1,4]++tail) [] 0 1 0 1 9
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([1,4]++tail) [] 0 1 0 1 9
    [(5,1,0),(5,1,1)] (fun _ => False) hi3_step_319 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_631 ([]++tail)
  · exact hi3_empty_12 ([4]++tail)

#print axioms hi3_empty_632

theorem hi3_empty_633 (tail : List Nat) :
    PrefixPortCover ([15,11,1,4]++tail) [] 0 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([11,1,4]++tail) [] 0 0 0 1 7
    [(9,0,0),(9,0,1)] (fun _ => False) hi3_step_320 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_628 ([4]++tail)
  · exact hi3_empty_632 ([]++tail)

#print axioms hi3_empty_633

theorem hi3_empty_634 (tail : List Nat) :
    PrefixPortCover ([10,15,11,1,4]++tail) [] 0 1 0 0 3
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15,11,1,4]++tail) [] 0 1 0 0 3
    [(3,0,0),(3,0,1)] (fun _ => False) hi3_step_262 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_627 ([4]++tail)
  · exact hi3_empty_633 ([]++tail)

#print axioms hi3_empty_634

theorem hi3_empty_635 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 0 5
    [] (fun _ => False) hi3_step_321 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_635

theorem hi3_empty_636 (tail : List Nat) :
    PrefixPortCover ([15]++tail) [] 0 1 1 1 6
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 15 ([]++tail) [] 0 1 1 1 6
    [] (fun _ => False) hi3_step_322 ?_
  intro edge hedge
  cases hedge

#print axioms hi3_empty_636

theorem hi3_empty_637 (tail : List Nat) :
    PrefixPortCover ([10,15]++tail) [] 0 1 0 1 4
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([15]++tail) [] 0 1 0 1 4
    [(7,1,0),(7,1,1)] (fun _ => False) hi3_step_263 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_635 ([]++tail)
  · exact hi3_empty_636 ([]++tail)

#print axioms hi3_empty_637

theorem hi3_empty_638 (tail : List Nat) :
    PrefixPortCover ([10,10,15,11,1,4]++tail) [] 1 0 0 1 7
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 10 ([10,15,11,1,4]++tail) [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun _ => False) hi3_step_264 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_634 ([]++tail)
  · exact hi3_empty_637 ([11,1,4]++tail)

#print axioms hi3_empty_638

theorem hi3_empty_639 (tail : List Nat) :
    PrefixPortCover ([11,10,10,15,11,1,4]++tail) [] 0 0 1 0 5
      (fun _ => False) := by
  refine prefix_cons_cover_of_edges 11 ([10,10,15,11,1,4]++tail) [] 0 0 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) hi3_step_157 ?_
  intro edge hedge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
  rcases hedge with rfl | rfl
  · exact hi3_empty_625 ([]++tail)
  · exact hi3_empty_638 ([]++tail)

#print axioms hi3_empty_639

end PhaseTwentySixTwentyEightHighThreePrefixRows
end UniformCapLeftTailDynamics
