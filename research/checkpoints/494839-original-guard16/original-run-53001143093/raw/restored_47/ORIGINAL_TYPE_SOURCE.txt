import P196.OriginalArithmeticGuard.CanonicalSafeSources

noncomputable section
namespace P196.OriginalArithmeticGuard.CanonicalSafeSources

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.OddNearFullFirstEdge
open P196.OriginalArithmeticGuard.OddTwoStepNormalForm
open P196.OriginalArithmeticGuard.CanonicalGrowingEntry
open P196.OriginalForwardImage.SafePreimage
set_option autoImplicit false
set_option Elab.async false

example (a h k : Nat)
    (ha : 1 ≤ a) (hh0 : 1 ≤ h) (hh9 : h ≤ 9) :
    ¬ FiniteBad (EvenCollarFamily.sourceWord a h k) :=
  even_source_not_bad a h k ha hh0 hh9

example (a h k : Nat) (ha : 3 ≤ a) :
    ¬ FiniteBad (GrowingCollarFamily.sourceWord a h k) :=
  odd_source_not_bad a h k ha

example {N : Nat} (M : DFA N)
    (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hG : carry (columns w) (width w) = 1) :
    ¬ FiniteBad (canonicalPredecessor (columns w) (width w) m) :=
  provenance_canonical_not_bad M v m w old hG

example {N Q : Nat}
    (M : DFA N) (C : DFA Q) (hc : Closed M)
    (hC : ∀ u : Word, C.accepts u ↔
      Ready u ∧ ¬ FiniteBad u ∧ M.accepts (stepWord u))
    (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hG : carry (columns w) (width w) = 1) :
    C.accepts (canonicalPredecessor (columns w) (width w) m) :=
  canonical_accepted_in_safe_preimage M C hc hC v m w old hG

example {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word)) :
    ∃ Q : Nat, ∃ C : DFA Q,
      Closed C ∧ Safe C ∧ C.accepts (⟨[7], some 18⟩ : Word) ∧
      (∀ u : Word, C.accepts u ↔
        Ready u ∧ ¬ FiniteBad u ∧ M.accepts (stepWord u)) ∧
      (∀ u : Word, Ready u → M.accepts u → C.accepts u) ∧
      (∀ (v : Word) (m : Nat) (w : Word),
        OddEntryProvenance M v m w →
        carry (columns w) (width w) = 1 →
        C.accepts (canonicalPredecessor (columns w) (width w) m)) :=
  original_canonical_sources_accepted M hc hs hseed

end P196.OriginalArithmeticGuard.CanonicalSafeSources

#print axioms P196.OriginalArithmeticGuard.CanonicalSafeSources.even_source_not_bad
#print axioms P196.OriginalArithmeticGuard.CanonicalSafeSources.odd_source_not_bad
#print axioms P196.OriginalArithmeticGuard.CanonicalSafeSources.provenance_canonical_not_bad
#print axioms P196.OriginalArithmeticGuard.CanonicalSafeSources.canonical_accepted_in_safe_preimage
#print axioms P196.OriginalArithmeticGuard.CanonicalSafeSources.original_canonical_sources_accepted

end
