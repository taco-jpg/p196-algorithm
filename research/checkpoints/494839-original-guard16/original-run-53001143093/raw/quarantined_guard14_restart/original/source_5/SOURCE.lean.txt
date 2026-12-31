import P196.OriginalArithmeticGuard.SelfSaturatedCanonicalInvariant

/-!
Canonical replacements restart inside one fixed two-step refinement.
The replacement source is accepted by C; its second image and every member
of a supplied original forward chain are accepted by the SAME P.
No equality of the machines, cofinal entry, later odd return, stock growth,
cap cycle, or all-N obstruction is assumed or concluded.
-/
namespace P196.OriginalArithmeticGuard.SaturatedCanonicalReturn

open DecimalDigits FoldedDecimal
open Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.TwoStepRefinement
open P196.OriginalArithmeticGuard.OddTwoStepNormalForm
open P196.OriginalArithmeticGuard.CanonicalGrowingEntry
open P196.OriginalArithmeticGuard.SelfSaturatedCanonicalInvariant

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The precise extra source-coverage condition required to identify
C's accepted language with its two-step refinement. -/
def TwoStepSourceCoverage {N : Nat} (C : DFA N) : Prop :=
  ∀ v : Agent107.FoldedTransducer.Word, C.accepts v →
    v ≠ seedWord → v ≠ stepWord seedWord →
    ∃ w : Agent107.FoldedTransducer.Word,
      Ready w ∧ C.accepts w ∧ G w ∧ v = stepWord (stepWord w)

/-- This is equality of accepted languages, not equality of DFA records.
First-image saturation does not occur in the required coverage statement. -/
theorem accepted_languages_equal_iff_coverage {N K : Nat}
    (C : DFA N) (P : DFA K) (hc : Closed C)
    (hseed : C.accepts seedWord)
    (hP : ∀ v : Agent107.FoldedTransducer.Word,
      P.accepts v ↔ H2 C v) :
    (∀ v : Agent107.FoldedTransducer.Word, P.accepts v ↔ C.accepts v) ↔
      TwoStepSourceCoverage C := by
  constructor
  · intro heq v hv h0 h1
    have hvP : P.accepts v := (heq v).mpr hv
    rcases (hP v).mp hvP with h | h | h
    · exact False.elim (h0 h)
    · exact False.elim (h1 h)
    · exact h
  · intro hcover v
    constructor
    · intro hv
      exact H2_subset C hc hseed v ((hP v).mp hv)
    · intro hv
      apply (hP v).mpr
      by_cases h0 : v = seedWord
      · exact Or.inl h0
      · by_cases h1 : v = stepWord seedWord
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (hcover v hv h0 h1))

/-- An actually supplied uncovered accepted word separates the languages.
This does not assert such a word exists for an original safe invariant. -/
theorem uncovered_word_separates {N K : Nat}
    (C : DFA N) (P : DFA K)
    (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u)
    (v : Agent107.FoldedTransducer.Word) (hv : C.accepts v)
    (h0 : v ≠ seedWord) (h1 : v ≠ stepWord seedWord)
    (huncovered : ¬ ∃ w : Agent107.FoldedTransducer.Word,
      Ready w ∧ C.accepts w ∧ G w ∧ v = stepWord (stepWord w)) :
    ¬ P.accepts v ∧
      ¬ (∀ u : Agent107.FoldedTransducer.Word,
        P.accepts u ↔ C.accepts u) := by
  have hn : ¬ P.accepts v := by
    intro hp
    rcases (hP v).mp hp with h | h | h
    · exact h0 h
    · exact h1 h
    · exact huncovered h
  exact ⟨hn, fun heq => hn ((heq v).mpr hv)⟩

/-- Any Ready/G source accepted by C enters P after its literal two steps.
Acceptance of the source by P is neither required nor inferred. -/
theorem source_second_image_accepted {N K : Nat}
    (C : DFA N) (P : DFA K)
    (hP : ∀ v : Agent107.FoldedTransducer.Word,
      P.accepts v ↔ H2 C v)
    (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (ha : C.accepts w) (hg : G w) :
    P.accepts (stepWord (stepWord w)) := by
  exact (hP _).mpr (Or.inr (Or.inr ⟨w, hr, ha, hg, rfl⟩))

/-- The canonical replacement retains its complete first image and its
second-image word v, accepted by the SAME fixed refinement P. -/
theorem canonical_restart {N K : Nat}
    (C : DFA N) (P : DFA K) (hsat : SafeImageSaturated C)
    (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u)
    (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (w : Agent107.FoldedTransducer.Word)
    (old : OddEntryProvenance C v m w)
    (hG : carry (columns w) (width w) = 1) :
    let z := canonicalPredecessor (columns w) (width w) m
    Ready z ∧ C.accepts z ∧ G z ∧
      carry (columns z) (width z) = 1 ∧
      stepWord z = stepWord w ∧ v = stepWord (stepWord z) ∧
      P.accepts v := by
  obtain ⟨hr, ha, hg, hcarry, he, hv⟩ :=
    saturated_canonical_history C hsat v m w old hG
  refine ⟨hr, ha, hg, hcarry, he, hv, ?_⟩
  rw [hv]
  exact source_second_image_accepted C P hP _ hr ha hg

/-- Reuse the accepted original finite-path closure theorem. The list is
a supplied exact path from SAME v, not a new trajectory search. -/
theorem canonical_forward_chain {N K : Nat}
    (C : DFA N) (P : DFA K) (hcP : Closed P)
    (hsat : SafeImageSaturated C)
    (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u)
    (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (w : Agent107.FoldedTransducer.Word)
    (old : OddEntryProvenance C v m w)
    (hG : carry (columns w) (width w) = 1)
    (ws : List Agent107.FoldedTransducer.Word)
    (hchain : checkForwardChain v ws = true) :
    ∀ u ∈ v :: ws, P.accepts u := by
  have hv := (canonical_restart C P hsat hP v m w old hG).2.2.2.2.2.2
  exact forwardChain_accepted P hcP v ws hchain hv

/-- If a later member really has the odd entry shape, its source belongs
to C itself. A growing replacement reuses that same C and state space.
No occurrence of this later shape or of the growing arm is inferred. -/
theorem canonical_return_source {N K : Nat}
    (C : DFA N) (P : DFA K)
    (hcC : Closed C) (hsC : Safe C) (hcP : Closed P)
    (hsat : SafeImageSaturated C)
    (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u)
    (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (w : Agent107.FoldedTransducer.Word)
    (old : OddEntryProvenance C v m w)
    (hG : carry (columns w) (width w) = 1)
    (ws : List Agent107.FoldedTransducer.Word)
    (hchain : checkForwardChain v ws = true)
    (u : Agent107.FoldedTransducer.Word) (hu : u ∈ v :: ws)
    (r : Nat) (hshape : OddNearFull18At u r) :
    ∃ w' : Agent107.FoldedTransducer.Word,
      OddEntryProvenance C u r w' ∧
        (carry (columns w') (width w') = 1 →
          let z' := canonicalPredecessor (columns w') (width w') r
          Ready z' ∧ C.accepts z' ∧ G z' ∧
            carry (columns z') (width z') = 1 ∧
            stepWord z' = stepWord w' ∧ u = stepWord (stepWord z')) := by
  have huP := canonical_forward_chain C P hcP hsat hP
    v m w old hG ws hchain u hu
  obtain ⟨w', nextEntry⟩ := H2_odd_entry_provenance C hcC hsC
    u r ((hP u).mp huP) hshape
  exact ⟨w', nextEntry,
    fun hG' => saturated_canonical_history C hsat u r w' nextEntry hG'⟩

/-- One fixed pair C,P supports every finite sequence of genuine returns:
canonicalization is inside C and checked continuation is inside P. -/
def CanonicalReturnClosed {N K : Nat} (C : DFA N) (P : DFA K) : Prop :=
  ∀ (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (w : Agent107.FoldedTransducer.Word),
    OddEntryProvenance C v m w →
    carry (columns w) (width w) = 1 →
    C.accepts (canonicalPredecessor (columns w) (width w) m) ∧
      P.accepts v ∧
      ∀ (ws : List Agent107.FoldedTransducer.Word),
        checkForwardChain v ws = true →
        ∀ u ∈ v :: ws, P.accepts u ∧
          ∀ r : Nat, OddNearFull18At u r →
            ∃ w' : Agent107.FoldedTransducer.Word,
              OddEntryProvenance C u r w' ∧
                (carry (columns w') (width w') = 1 →
                  let z' := canonicalPredecessor (columns w') (width w') r
                  Ready z' ∧ C.accepts z' ∧ G z' ∧
                    carry (columns z') (width z') = 1 ∧
                    stepWord z' = stepWord w' ∧
                    u = stepWord (stepWord z'))

theorem same_canonical_return_closed {N K : Nat}
    (C : DFA N) (P : DFA K)
    (hcC : Closed C) (hsC : Safe C) (hcP : Closed P)
    (hsat : SafeImageSaturated C)
    (hP : ∀ u : Agent107.FoldedTransducer.Word,
      P.accepts u ↔ H2 C u) :
    CanonicalReturnClosed C P := by
  intro v m w old hG
  have hr := canonical_restart C P hsat hP v m w old hG
  refine ⟨hr.2.1, hr.2.2.2.2.2.2, ?_⟩
  intro ws hchain u hu
  refine ⟨canonical_forward_chain C P hcP hsat hP
    v m w old hG ws hchain u hu, ?_⟩
  intro r hshape
  exact canonical_return_source C P hcC hsC hcP hsat hP
    v m w old hG ws hchain u hu r hshape

/-- Original Closed/Safe/seed premises produce one fixed saturated C and
one fixed exact H2 refinement P with the restart property. Language equality
is characterized by additional source coverage, and is not a conclusion. -/
theorem original_self_saturated_returns {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word)) :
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
        TwoStepSourceCoverage C) := by
  obtain ⟨Q, C, K, P, hcC, hsC, hseedC, hsat,
    hcP, hsP, hseedP, hP, hgood, hsubset, hprovenance⟩ :=
    original_self_saturated_two_step M hc hs hseed
  exact ⟨Q, C, K, P, hcC, hsC, hseedC, hsat,
    hcP, hsP, hseedP, hP, hgood, hsubset, hprovenance,
    same_canonical_return_closed C P hcC hsC hcP hsat hP,
    (accepted_languages_equal_iff_coverage C P hcC hseedC hP)⟩

#print axioms accepted_languages_equal_iff_coverage
#print axioms uncovered_word_separates
#print axioms source_second_image_accepted
#print axioms canonical_restart
#print axioms canonical_forward_chain
#print axioms canonical_return_source
#print axioms same_canonical_return_closed
#print axioms original_self_saturated_returns

end P196.OriginalArithmeticGuard.SaturatedCanonicalReturn
