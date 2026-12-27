import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A uniform residue coordinate for the new quotient refinement.
This source records finite arithmetic separation of the four aliases.
The already known ordinary-orbit modular laws are not reproved here.
The stored coefficient center is twice its ordinary digit; none contributes zero. -/
namespace Agent104.DFASafety.NativeRefinements.UniformPairResidueProfile0001

def prefixResidue (xs : List Nat) : Nat := xs.sum % 9
def terminalResidue (r : Nat) (c : Option Nat) : Nat :=
  (r + (c.getD 0) / 2) % 9

theorem current_four_aliases_separated :
    prefixResidue [6, 13] ≠ prefixResidue [18, 6] ∧
    prefixResidue [10, 5, 9] ≠ prefixResidue [16, 4] ∧
    prefixResidue [6, 8, 11] ≠ prefixResidue [16, 12] ∧
    prefixResidue [15, 0] ≠ prefixResidue [14, 0] := by
  decide +kernel

theorem saved_bad_word_nonunit :
    terminalResidue (prefixResidue [5, 5, 5]) none % 3 = 0 := by
  decide +kernel

#print axioms current_four_aliases_separated
#print axioms saved_bad_word_nonunit
end Agent104.DFASafety.NativeRefinements.UniformPairResidueProfile0001
