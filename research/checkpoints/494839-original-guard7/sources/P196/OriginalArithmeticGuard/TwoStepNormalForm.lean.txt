import P196.OriginalArithmeticGuard.TwoStepRefinement
import P196.OriginalForwardImage.Recognizer

/-! Join the exact original forward-image construction to two-step provenance.
This is a normal-form theorem for a hypothetical original Closed/Safe DFA.
It does not prove that such a DFA exists, or that none exists. -/
namespace P196.OriginalArithmeticGuard.TwoStepRefinement

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard

set_option autoImplicit false
set_option Elab.async false

theorem exact_forward_images : ExactForwardImages := by
  intro N A
  exact P196.OriginalForwardImage.exists_forward_image N A

theorem original_two_step_normal_form {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word)) :
    ∃ K : Nat, ∃ P : DFA K,
      Closed P ∧ Safe P ∧ P.accepts (⟨[7], some 18⟩ : Word) ∧
      (∀ v : Word, P.accepts v ↔ H2 M v) ∧
      ∀ v : Word, P.accepts v →
        Ready v ∧ G v ∧ ¬ NearFull18 v :=
  original_two_step_normal_form_of_image exact_forward_images M hc hs hseed

#print axioms exact_forward_images
#print axioms original_two_step_normal_form

end P196.OriginalArithmeticGuard.TwoStepRefinement
