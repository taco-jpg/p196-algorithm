import P196.FoldedDFAMonitor.Native22CoreFacts.CheckedGraph
import P196.FoldedDFAMonitor.Native22CoreFacts.Projection
import P196.FoldedDFAMonitor.Native22CoreFacts.ReusedFacts

namespace Agent104.DFASafety.Native22CoreFacts
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

theorem selected_negative_words_rejected {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) :
    ∀ w ∈ selectedNegativeWords, ¬ M.accepts w := by
  have hall := checked_entries_rejected M hc hs wordAt parentAt baseCount totalCount
    (base_words_rejected M hc hs) new_entries_checked
  intro w hw
  rw [negative_projection_exact] at hw
  simp only [projectedNegativeWords, List.mem_append, or_assoc] at hw
  rcases hw with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [ProjectionParts.Part00.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part00.indices_bounded i hi)
  · rw [ProjectionParts.Part01.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part01.indices_bounded i hi)
  · rw [ProjectionParts.Part02.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part02.indices_bounded i hi)
  · rw [ProjectionParts.Part03.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part03.indices_bounded i hi)
  · rw [ProjectionParts.Part04.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part04.indices_bounded i hi)
  · rw [ProjectionParts.Part05.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part05.indices_bounded i hi)
  · rw [ProjectionParts.Part06.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part06.indices_bounded i hi)
  · rw [ProjectionParts.Part07.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part07.indices_bounded i hi)
  · rw [ProjectionParts.Part08.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part08.indices_bounded i hi)
  · rw [ProjectionParts.Part09.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part09.indices_bounded i hi)
  · rw [ProjectionParts.Part10.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part10.indices_bounded i hi)
  · rw [ProjectionParts.Part11.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part11.indices_bounded i hi)
  · rw [ProjectionParts.Part12.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part12.indices_bounded i hi)
  · rw [ProjectionParts.Part13.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part13.indices_bounded i hi)
  · rw [ProjectionParts.Part14.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part14.indices_bounded i hi)
  · rw [ProjectionParts.Part15.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part15.indices_bounded i hi)
  · rw [ProjectionParts.Part16.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part16.indices_bounded i hi)
  · rw [ProjectionParts.Part17.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part17.indices_bounded i hi)
  · rw [ProjectionParts.Part18.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part18.indices_bounded i hi)
  · rw [ProjectionParts.Part19.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part19.indices_bounded i hi)
  · rw [ProjectionParts.Part20.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part20.indices_bounded i hi)
  · rw [ProjectionParts.Part21.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part21.indices_bounded i hi)
  · rw [ProjectionParts.Part22.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part22.indices_bounded i hi)
  · rw [ProjectionParts.Part23.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part23.indices_bounded i hi)
  · rw [ProjectionParts.Part24.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part24.indices_bounded i hi)
  · rw [ProjectionParts.Part25.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part25.indices_bounded i hi)
  · rw [ProjectionParts.Part26.projection_exact] at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact hall i (ProjectionParts.Part26.indices_bounded i hi)

#print axioms selected_negative_words_rejected
end Agent104.DFASafety.Native22CoreFacts
