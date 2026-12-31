import P196.OriginalForwardImage.SafePreimage

noncomputable section
namespace P196.OriginalForwardImage.SafePreimage

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (intersection intersection_accepts ready_foldPrefix stepWord_foldPrefix)
open P196.OriginalArithmeticGuard.CurrentBadComplement
open P196.OriginalForwardImage.Preimage
open P196.OriginalForwardImage.PreimageClosure
set_option autoImplicit false
set_option Elab.async false

example {K : Nat} (B : DFA K) : DFA (K * 6) :=
  safeFilter B

example {K : Nat} (B : DFA K) (w : Word) :
    (safeFilter B).accepts w ↔ B.accepts w ∧ ¬ FiniteBad w :=
  safeFilter_accepts B w

example {N K : Nat} (M : DFA N) (B : DFA K)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w))
    (w : Word) :
    (safeFilter B).accepts w ↔
      Ready w ∧ ¬ FiniteBad w ∧ M.accepts (stepWord w) :=
  safeFilter_exact M B hB w

example {N K : Nat} (M : DFA N) (B : DFA K)
    (hc : Closed M) (hs : Safe M)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w)) :
    Closed (safeFilter B) :=
  safeFilter_closed M B hc hs hB

example {K : Nat} (B : DFA K) :
    Safe (safeFilter B) :=
  safeFilter_safe B

example {N K : Nat} (M : DFA N) (B : DFA K)
    (hc : Closed M) (hs : Safe M)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w))
    (w : Word) (hr : Ready w) (ha : M.accepts w) :
    (safeFilter B).accepts w :=
  original_ready_word_included M B hc hs hB w hr ha

example {N K : Nat}
    (M : DFA N) (B : DFA K) (hc : Closed M)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w))
    (w z : Word) (hw : Ready w) (hz : Ready z)
    (ha : M.accepts w) (he : stepWord z = stepWord w)
    (hn : ¬ FiniteBad z) : (safeFilter B).accepts z :=
  same_image_safe_alternative_accepted M B hc hB w z hw hz ha he hn

example {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word)) :
    ∃ Q : Nat, ∃ C : DFA Q,
      Closed C ∧ Safe C ∧ C.accepts (⟨[7], some 18⟩ : Word) ∧
      (∀ w : Word, C.accepts w ↔
        Ready w ∧ ¬ FiniteBad w ∧ M.accepts (stepWord w)) ∧
      (∀ w : Word, Ready w → M.accepts w → C.accepts w) ∧
      (∀ w z : Word, Ready w → Ready z → M.accepts w →
        stepWord z = stepWord w → ¬ FiniteBad z → C.accepts z) :=
  original_safe_preimage_normal_form M hc hs hseed

end P196.OriginalForwardImage.SafePreimage

#print axioms P196.OriginalForwardImage.SafePreimage.safeFilter_accepts
#print axioms P196.OriginalForwardImage.SafePreimage.safeFilter_exact
#print axioms P196.OriginalForwardImage.SafePreimage.safeFilter_closed
#print axioms P196.OriginalForwardImage.SafePreimage.safeFilter_safe
#print axioms P196.OriginalForwardImage.SafePreimage.original_ready_word_included
#print axioms P196.OriginalForwardImage.SafePreimage.same_image_safe_alternative_accepted
#print axioms P196.OriginalForwardImage.SafePreimage.original_safe_preimage_normal_form

end
