import P196.OriginalForwardImage.SafePreimage
import P196.OriginalArithmeticGuard.CanonicalGrowingEntry

/-!
A single new original Closed/Safe DFA accepts all canonical growing sources
attached to accepted provenance in the same original M. Current non-Badness
is proved from literal coefficients, rather than inferred from the image.
-/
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
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem even_source_not_bad (a h k : Nat)
    (ha : 1 ≤ a) (hh0 : 1 ≤ h) (hh9 : h ≤ 9) :
    ¬ FiniteBad (EvenCollarFamily.sourceWord a h k) := by
  intro hb
  rcases hb with hlow | ⟨hhead, hzero⟩
  · have h0 := hlow ⟨0, by rw [EvenCollarFamily.source_width]; omega⟩
    rw [EvenCollarFamily.source_head] at h0
    omega
  · rw [EvenCollarFamily.source_head] at hhead
    have ha2 : a = 2 := by omega
    have h1 := hzero ⟨1, by rw [EvenCollarFamily.source_width]; omega⟩
    rw [EvenCollarFamily.source_second] at h1
    by_cases hk : k = 0
    · rw [if_pos hk] at h1
      omega
    · rw [if_neg hk] at h1
      omega

theorem odd_source_not_bad (a h k : Nat) (ha : 3 ≤ a) :
    ¬ FiniteBad (GrowingCollarFamily.sourceWord a h k) := by
  intro hb
  rcases hb with hlow | ⟨hhead, _⟩
  · have h0 := hlow ⟨0, by rw [GrowingCollarFamily.source_width]; omega⟩
    rw [GrowingCollarFamily.source_head] at h0
    omega
  · rw [GrowingCollarFamily.source_head] at hhead
    omega

/-- Current non-Badness of the SAME canonical source in every actual
first-growing provenance, with both stock parities retained. -/
theorem provenance_canonical_not_bad {N : Nat} (M : DFA N)
    (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hG : carry (columns w) (width w) = 1) :
    ¬ FiniteBad (canonicalPredecessor (columns w) (width w) m) := by
  have hhead := old.first_edge.prior.head_positive
  have hinner := old.first_edge.prior.inner_bound
  have hcenter := old.first_edge.prior.center_high
  have hbound := old.first_edge.growing_center_bound hG
  unfold canonicalPredecessor canonicalSource
  by_cases hn : (m - 2) % 2 = 0
  · rw [if_pos hn]
    exact even_source_not_bad _ _ _ hhead (by omega) (by omega)
  · rw [if_neg hn]
    have hn1 : (m - 2) % 2 = 1 := by omega
    have hup := old.first_edge.growing_caps hn1 hG
    have ha : 3 ≤ nextColumns (columns w) (width w) 0 := by
      rcases hup with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> omega
    exact odd_source_not_bad _ _ _ ha

theorem canonical_accepted_in_safe_preimage {N Q : Nat}
    (M : DFA N) (C : DFA Q) (hc : Closed M)
    (hC : ∀ u : Word, C.accepts u ↔
      Ready u ∧ ¬ FiniteBad u ∧ M.accepts (stepWord u))
    (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hG : carry (columns w) (width w) = 1) :
    C.accepts (canonicalPredecessor (columns w) (width w) m) := by
  obtain ⟨_, hr, _, _, he, _⟩ :=
    provenance_canonical_middle M v m w old hG
  apply (hC _).mpr
  refine ⟨hr, provenance_canonical_not_bad M v m w old hG, ?_⟩
  rw [he]
  exact ready_step_accepted M hc old.source_ready old.source_accepted

/-- The new finite DFA is chosen once, before all provenance witnesses.
This is not a separate language choice for each source or stock value. -/
theorem original_canonical_sources_accepted {N : Nat} (M : DFA N)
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
        C.accepts (canonicalPredecessor (columns w) (width w) m)) := by
  obtain ⟨Q, C, hcC, hsC, hseedC, hC, hcontains, _⟩ :=
    original_safe_preimage_normal_form M hc hs hseed
  refine ⟨Q, C, hcC, hsC, hseedC, hC, hcontains, ?_⟩
  intro v m w old hG
  exact canonical_accepted_in_safe_preimage M C hc hC v m w old hG

#print axioms even_source_not_bad
#print axioms odd_source_not_bad
#print axioms provenance_canonical_not_bad
#print axioms canonical_accepted_in_safe_preimage
#print axioms original_canonical_sources_accepted

end P196.OriginalArithmeticGuard.CanonicalSafeSources
