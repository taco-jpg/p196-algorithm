import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! Literal residue diagnosis for the saved Rolling16 one-alias rejection.
No physical step, Ready predicate, or Bad predicate is reevaluated here.
The accepted-side wording describes its role in the saved Horn witness;
canonical acceptance and rejection are not established by this file. -/
namespace Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001
open Agent107.FoldedTransducer
set_option Elab.async false

def acceptedSide : Word := ⟨[13, 0, 9, 8, 12], some 8⟩
def negativeInput : Word := ⟨[13, 0, 13, 8, 8], some 8⟩

theorem same_length_and_center :
    acceptedSide.pairs.length = negativeInput.pairs.length ∧
    acceptedSide.center = negativeInput.center := by
  decide +kernel

theorem same_complete_mod4_word :
    acceptedSide.pairs.map (fun n => n % 4) =
      negativeInput.pairs.map (fun n => n % 4) := by
  decide +kernel

theorem every_mod4_only_summary_agrees {α : Type} (f : List Nat → α) :
    f (acceptedSide.pairs.map (fun n => n % 4)) =
      f (negativeInput.pairs.map (fun n => n % 4)) :=
  congrArg f same_complete_mod4_word

theorem located_differences :
    acceptedSide.pairs.getD 2 0 = 9 ∧
    negativeInput.pairs.getD 2 0 = 13 ∧
    acceptedSide.pairs.getD 4 0 = 12 ∧
    negativeInput.pairs.getD 4 0 = 8 := by
  decide +kernel

theorem rightmost_mod8_distinguishes :
    acceptedSide.pairs.getD 4 0 % 8 ≠
      negativeInput.pairs.getD 4 0 % 8 := by
  decide +kernel

#print axioms same_complete_mod4_word
#print axioms every_mod4_only_summary_agrees
#print axioms rightmost_mod8_distinguishes
end Agent104.DFASafety.NativeRefinements.RollingPairResidueCollision0001
