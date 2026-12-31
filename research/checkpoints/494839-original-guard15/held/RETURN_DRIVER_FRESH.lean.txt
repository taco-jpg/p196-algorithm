import P196.OriginalArithmeticGuard.SaturatedCanonicalReturn

namespace P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.PublicTypeAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.TwoStepRefinement
open P196.OriginalArithmeticGuard.OddTwoStepNormalForm
open P196.OriginalArithmeticGuard.CanonicalGrowingEntry
open P196.OriginalArithmeticGuard.SelfSaturatedCanonicalInvariant
open P196.OriginalArithmeticGuard.SaturatedCanonicalReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

noncomputable section

example :
  ∀ (N : Nat) (C : DFA N),
  Prop
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.TwoStepSourceCoverage

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K) (hc : Closed C) (hseed : C.accepts seedWord) (hP : ∀ v : Agent107.FoldedTransducer.Word,
      P.accepts v ↔ H2 C v),
  (∀ v : Agent107.FoldedTransducer.Word, P.accepts v ↔ C.accepts v) ↔
      TwoStepSourceCoverage C
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.accepted_languages_equal_iff_coverage

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K) (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u) (v : Agent107.FoldedTransducer.Word) (hv : C.accepts v) (h0 : v ≠ seedWord) (h1 : v ≠ stepWord seedWord) (huncovered : ¬ ∃ w : Agent107.FoldedTransducer.Word,
      Ready w ∧ C.accepts w ∧ G w ∧ v = stepWord (stepWord w)),
  ¬ P.accepts v ∧
      ¬ (∀ u : Agent107.FoldedTransducer.Word,
        P.accepts u ↔ C.accepts u)
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.uncovered_word_separates

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K) (hP : ∀ v : Agent107.FoldedTransducer.Word,
      P.accepts v ↔ H2 C v) (w : Agent107.FoldedTransducer.Word) (hr : Ready w) (ha : C.accepts w) (hg : G w),
  P.accepts (stepWord (stepWord w))
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.source_second_image_accepted

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K) (hsat : SafeImageSaturated C) (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u) (v : Agent107.FoldedTransducer.Word) (m : Nat) (w : Agent107.FoldedTransducer.Word) (old : OddEntryProvenance C v m w) (hG : carry (columns w) (width w) = 1),
  let z := canonicalPredecessor (columns w) (width w) m;
    Ready z ∧ C.accepts z ∧ G z ∧
      carry (columns z) (width z) = 1 ∧
      stepWord z = stepWord w ∧ v = stepWord (stepWord z) ∧
      P.accepts v
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.canonical_restart

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K) (hcP : Closed P) (hsat : SafeImageSaturated C) (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u) (v : Agent107.FoldedTransducer.Word) (m : Nat) (w : Agent107.FoldedTransducer.Word) (old : OddEntryProvenance C v m w) (hG : carry (columns w) (width w) = 1) (ws : List Agent107.FoldedTransducer.Word) (hchain : checkForwardChain v ws = true),
  ∀ u ∈ v :: ws, P.accepts u
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.canonical_forward_chain

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K) (hcC : Closed C) (hsC : Safe C) (hcP : Closed P) (hsat : SafeImageSaturated C) (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u) (v : Agent107.FoldedTransducer.Word) (m : Nat) (w : Agent107.FoldedTransducer.Word) (old : OddEntryProvenance C v m w) (hG : carry (columns w) (width w) = 1) (ws : List Agent107.FoldedTransducer.Word) (hchain : checkForwardChain v ws = true) (u : Agent107.FoldedTransducer.Word) (hu : u ∈ v :: ws) (r : Nat) (hshape : OddNearFull18At u r),
  ∃ w' : Agent107.FoldedTransducer.Word,
      OddEntryProvenance C u r w' ∧
        (carry (columns w') (width w') = 1 →
          let z' := canonicalPredecessor (columns w') (width w') r
          Ready z' ∧ C.accepts z' ∧ G z' ∧
            carry (columns z') (width z') = 1 ∧
            stepWord z' = stepWord w' ∧ u = stepWord (stepWord z'))
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.canonical_return_source

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K),
  Prop
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.CanonicalReturnClosed

example :
  ∀ (N K : Nat) (C : DFA N) (P : DFA K) (hcC : Closed C) (hsC : Safe C) (hcP : Closed P) (hsat : SafeImageSaturated C) (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u),
  CanonicalReturnClosed C P
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.same_canonical_return_closed

example :
  ∀ (N : Nat) (M : DFA N) (hc : Closed M) (hs : Safe M) (hseed : M.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word)),
  ∃ Q : Nat, ∃ C : DFA Q, ∃ K : Nat, ∃ P : DFA K,
      Closed C ∧ Safe C ∧
      C.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word) ∧
      SafeImageSaturated C ∧ Closed P ∧ Safe P ∧
      P.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word) ∧
      (∀ v : Agent107.FoldedTransducer.Word, P.accepts v ↔ H2 C v) ∧
      (∀ v : Agent107.FoldedTransducer.Word, P.accepts v →
        Ready v ∧ G v ∧ ¬ NearFull18 v) ∧
      (∀ v : Agent107.FoldedTransducer.Word, P.accepts v → C.accepts v) ∧
      (∀ (v : Agent107.FoldedTransducer.Word) (m : Nat),
        P.accepts v → OddNearFull18At v m →
        ∃ w : Agent107.FoldedTransducer.Word,
          OddEntryProvenance C v m w ∧
            (carry (columns w) (width w) = 1 →
              C.accepts (canonicalPredecessor (columns w) (width w) m))) ∧
      CanonicalReturnClosed C P ∧
      ((∀ v : Agent107.FoldedTransducer.Word, P.accepts v ↔ C.accepts v) ↔
        TwoStepSourceCoverage C)
  := @P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.original_self_saturated_returns

#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.accepted_languages_equal_iff_coverage
#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.uncovered_word_separates
#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.source_second_image_accepted
#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.canonical_restart
#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.canonical_forward_chain
#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.canonical_return_source
#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.same_canonical_return_closed
#print axioms P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.original_self_saturated_returns

end
end P196.OriginalArithmeticGuard.SaturatedCanonicalReturn.PublicTypeAudit
