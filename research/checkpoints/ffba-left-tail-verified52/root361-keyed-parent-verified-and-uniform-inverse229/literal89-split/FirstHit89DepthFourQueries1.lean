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

theorem complete49 : Complete nextFast compactInitial 4 query49 answers49 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query49 answers49 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query50, answers50, ?_, complete50, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query49 query50 choose49_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query51, answers51, ?_, complete51, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query49 query51 choose49_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨15, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨6, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

theorem complete45 : Complete nextFast compactInitial 4 query45 answers45 := by
  apply split_checked nextFast compactInitial (carrierValues reach3) 3
    query45 answers45 supported3
  intro a
  rcases letter_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · refine Or.inr ⟨query46, answers46, ?_, complete46, ?_⟩
    · exact pullback_from_sources 7 (carrierValues reach3)
        query45 query46 choose45_7
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query47, answers47, ?_, complete47, ?_⟩
    · exact pullback_from_sources 8 (carrierValues reach3)
        query45 query47 choose45_8
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · refine Or.inr ⟨query48, answers48, ?_, complete48, ?_⟩
    · exact pullback_from_sources 9 (carrierValues reach3)
        query45 query48 choose45_9
        (by decide +kernel) (by decide +kernel)
    · decide +kernel
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨13, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨4, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩
  · exact Or.inl ⟨⟨2, by decide⟩, by decide +kernel⟩

#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete49
#print axioms P196.OriginalCountObserver.FirstHit89FibreCertificate.complete45

end P196.OriginalCountObserver.FirstHit89FibreCertificate
