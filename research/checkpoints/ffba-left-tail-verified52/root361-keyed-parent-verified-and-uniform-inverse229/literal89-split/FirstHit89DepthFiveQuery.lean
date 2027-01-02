import P196.OriginalCountObserver.FirstHit89SupportFour
import P196.OriginalCountObserver.FirstHit89DepthFourQueries1
import P196.OriginalCountObserver.FirstHit89DepthFourQueries2
import P196.OriginalCountObserver.FirstHit89DepthFourQueries3
import P196.OriginalCountObserver.FirstHit89DepthFourQueries4

namespace P196.OriginalCountObserver.FirstHit89FibreCertificate

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
open P196.OriginalCountObserver.StageThirtyThreeCompactExecution
open P196.OriginalCountObserver.StageThirtyThreeInverseCertificate
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FiniteFibreDecisionCertificate
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89PrefixFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 64000000

theorem complete1 : Complete nextFast compactInitial 5 query1 answers1 := by
  apply split_checked nextFast compactInitial (carrierValues reach4) 4
    query1 answers1 supported4
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query2, answers2, ?_, complete2, ?_⟩
    · exact pullback_from_sources 1 (carrierValues reach4)
        query1 query2 choose1_1
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query10, answers10, ?_, complete10, ?_⟩
    · exact pullback_from_sources 2 (carrierValues reach4)
        query1 query10 choose1_2
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query19, answers19, ?_, complete19, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach4)
        query1 query19 choose1_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query27, answers27, ?_, complete27, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach4)
        query1 query27 choose1_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query34, answers34, ?_, complete34, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach4)
        query1 query34 choose1_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query40, answers40, ?_, complete40, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach4)
        query1 query40 choose1_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query45, answers45, ?_, complete45, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach4)
        query1 query45 choose1_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query49, answers49, ?_, complete49, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach4)
        query1 query49 choose1_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨10, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨3, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨0, by decide⟩, by decide +kernel⟩

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete1

end P196.OriginalCountObserver.FirstHit89FibreCertificate
