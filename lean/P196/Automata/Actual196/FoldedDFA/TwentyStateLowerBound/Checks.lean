import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative01
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative02
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative03
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative04
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative05
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative06
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative07
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.Negative08
import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.ChecksParts.SelectedRows

/-! Composition of bounded finite checks for the unchanged twenty-prefix certificate.
All original endpoint statements and quantifiers are retained. -/
namespace Agent104.DFASafety.TwentyStateLowerBound
open FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem seed_checked :
    certificate.positiveSeed = ⟨[7], some 18⟩ := by
  decide +kernel

theorem positive_transitions_checked :
    checkForwardChain certificate.positiveSeed certificate.positiveTail = true := by
  decide +kernel

theorem negative_transitions_checked :
    ∀ i : Fin 183, checkBadChain (certificate.negative i).initial (certificate.negative i).tail = true := by
  intro i
  by_cases h01 : i.val < 24
  · exact negative_transitions_batch01 i (by omega) h01
  by_cases h02 : i.val < 48
  · exact negative_transitions_batch02 i (by omega) h02
  by_cases h03 : i.val < 72
  · exact negative_transitions_batch03 i (by omega) h03
  by_cases h04 : i.val < 96
  · exact negative_transitions_batch04 i (by omega) h04
  by_cases h05 : i.val < 120
  · exact negative_transitions_batch05 i (by omega) h05
  by_cases h06 : i.val < 144
  · exact negative_transitions_batch06 i (by omega) h06
  by_cases h07 : i.val < 168
  · exact negative_transitions_batch07 i (by omega) h07
  exact negative_transitions_batch08 i (by omega) i.isLt

theorem completions_checked :
    ∀ i : Fin 190,
      positiveCompletion certificate (certificate.row i) ∈ positiveWords certificate ∧
      negativeCompletion certificate (certificate.row i) =
        (certificate.negative (certificate.row i).witnessIndex).initial := by
  decide +kernel

theorem pair_coverage_checked :
    ∀ i j : Fin 20, i ≠ j → ∃ r : Fin 190,
      ((certificate.row r).positiveIndex = i ∧ (certificate.row r).negativeIndex = j) ∨
      ((certificate.row r).positiveIndex = j ∧ (certificate.row r).negativeIndex = i) := by
  intro i j hij
  exact ⟨selectedRow i j, selected_pair_coverage_checked i j hij⟩

theorem certificate_checked : Checked certificate :=
  ⟨seed_checked, positive_transitions_checked, negative_transitions_checked,
    completions_checked, pair_coverage_checked⟩

theorem positive_arithmetic_checked :
    checkArithmeticChain 196 archivePositiveIntegers.tail = true := by
  decide +kernel

theorem negative_arithmetic_checked :
    ∀ i : Fin 183, checkArithmeticTermination (archiveNegativeIntegers i) = true := by
  intro i
  by_cases h01 : i.val < 24
  · exact negative_arithmetic_batch01 i (by omega) h01
  by_cases h02 : i.val < 48
  · exact negative_arithmetic_batch02 i (by omega) h02
  by_cases h03 : i.val < 72
  · exact negative_arithmetic_batch03 i (by omega) h03
  by_cases h04 : i.val < 96
  · exact negative_arithmetic_batch04 i (by omega) h04
  by_cases h05 : i.val < 120
  · exact negative_arithmetic_batch05 i (by omega) h05
  by_cases h06 : i.val < 144
  · exact negative_arithmetic_batch06 i (by omega) h06
  by_cases h07 : i.val < 168
  · exact negative_arithmetic_batch07 i (by omega) h07
  exact negative_arithmetic_batch08 i (by omega) i.isLt

#print axioms seed_checked
#print axioms positive_transitions_checked
#print axioms negative_transitions_checked
#print axioms completions_checked
#print axioms pair_coverage_checked
#print axioms certificate_checked
#print axioms positive_arithmetic_checked
#print axioms negative_arithmetic_checked
end Agent104.DFASafety.TwentyStateLowerBound
