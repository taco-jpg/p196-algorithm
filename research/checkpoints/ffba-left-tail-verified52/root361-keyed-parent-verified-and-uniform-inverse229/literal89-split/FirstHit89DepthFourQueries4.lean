import P196.OriginalCountObserver.FirstHit89TerminalQueries
import P196.OriginalCountObserver.FirstHit89SupportThree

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

theorem complete10 : Complete nextFast compactInitial 4 query10 answers10 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query10 answers10 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query11, answers11, ?_, complete11, ?_⟩
    · exact pullback_from_sources 2 (carrierValues reach3)
        query10 query11 choose10_2
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query12, answers12, ?_, complete12, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach3)
        query10 query12 choose10_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query13, answers13, ?_, complete13, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach3)
        query10 query13 choose10_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query14, answers14, ?_, complete14, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach3)
        query10 query14 choose10_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query15, answers15, ?_, complete15, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query10 query15 choose10_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query16, answers16, ?_, complete16, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query10 query16 choose10_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query17, answers17, ?_, complete17, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query10 query17 choose10_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query18, answers18, ?_, complete18, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query10 query18 choose10_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨12, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨6, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

theorem complete2 : Complete nextFast compactInitial 4 query2 answers2 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query2 answers2 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query3, answers3, ?_, complete3, ?_⟩
    · exact pullback_from_sources 3 (carrierValues reach3)
        query2 query3 choose2_3
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query4, answers4, ?_, complete4, ?_⟩
    · exact pullback_from_sources 4 (carrierValues reach3)
        query2 query4 choose2_4
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query5, answers5, ?_, complete5, ?_⟩
    · exact pullback_from_sources 5 (carrierValues reach3)
        query2 query5 choose2_5
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query6, answers6, ?_, complete6, ?_⟩
    · exact pullback_from_sources 6 (carrierValues reach3)
        query2 query6 choose2_6
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query7, answers7, ?_, complete7, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query2 query7 choose2_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query8, answers8, ?_, complete8, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query2 query8 choose2_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query9, answers9, ?_, complete9, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query2 query9 choose2_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨5, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete10
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete2

end P196.OriginalCountObserver.FirstHit89FibreCertificate
