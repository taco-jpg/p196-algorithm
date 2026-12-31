import P196.OriginalForwardImage.PreimageClosure
import P196.OriginalArithmeticGuard.CurrentBadComplement

/-!
A finite Safe and Closed predecessor extension of an original invariant.
Current Bad words are explicitly filtered. Same-image alternatives are
accepted only when they are Ready and currently non-Bad.
-/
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
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def safeFilter {K : Nat} (B : DFA K) : DFA (K * 6) :=
  intersection B noBadDFA

theorem safeFilter_accepts {K : Nat} (B : DFA K) (w : Word) :
    (safeFilter B).accepts w ↔ B.accepts w ∧ ¬ FiniteBad w := by
  rw [safeFilter, intersection_accepts, noBadDFA_accepts]

theorem safeFilter_exact {N K : Nat} (M : DFA N) (B : DFA K)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w))
    (w : Word) :
    (safeFilter B).accepts w ↔
      Ready w ∧ ¬ FiniteBad w ∧ M.accepts (stepWord w) := by
  rw [safeFilter_accepts, hB w]
  constructor
  · rintro ⟨⟨hr, hm⟩, hn⟩
    exact ⟨hr, hn, hm⟩
  · rintro ⟨hr, hn, hm⟩
    exact ⟨⟨hr, hm⟩, hn⟩

theorem safeFilter_closed {N K : Nat} (M : DFA N) (B : DFA K)
    (hc : Closed M) (hs : Safe M)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w)) :
    Closed (safeFilter B) := by
  intro L q had hacc
  have hb := ((safeFilter_accepts B (foldPrefix L q)).mp hacc).1
  have hm := ((hB (foldPrefix L q)).mp hb).2
  have hnext : M.accepts
      (foldPrefix (nextWidth q L) (nextColumns q L)) := by
    simpa only [stepWord_foldPrefix had] using hm
  have hbnext := (exact_preimage_closed M B hc hB) L q had hb
  apply (safeFilter_accepts B _).mpr
  refine ⟨hbnext, ?_⟩
  intro hbad
  exact (ready_bad_rejected M hs
    (ready_foldPrefix (NormalizationBridge.admissible_next q L had))
    hbad) hnext

theorem safeFilter_safe {K : Nat} (B : DFA K) :
    Safe (safeFilter B) := by
  intro L q had hacc hbad
  have hn := ((safeFilter_accepts B (foldPrefix L q)).mp hacc).2
  exact hn (badWord_foldPrefix had hbad)

/-- Every original accepted Ready word remains in the new filtered language. -/
theorem original_ready_word_included {N K : Nat} (M : DFA N) (B : DFA K)
    (hc : Closed M) (hs : Safe M)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w))
    (w : Word) (hr : Ready w) (ha : M.accepts w) :
    (safeFilter B).accepts w := by
  apply (safeFilter_accepts B w).mpr
  refine ⟨same_image_predecessor_accepted M B hc hB w w hr hr ha rfl, ?_⟩
  intro hbad
  exact (ready_bad_rejected M hs hr hbad) ha

/-- A genuine new Safe language accepts every Ready, currently non-Bad
alternative with the same first image as an original accepted Ready word. -/
theorem same_image_safe_alternative_accepted {N K : Nat}
    (M : DFA N) (B : DFA K) (hc : Closed M)
    (hB : ∀ w : Word, B.accepts w ↔ Ready w ∧ M.accepts (stepWord w))
    (w z : Word) (hw : Ready w) (hz : Ready z)
    (ha : M.accepts w) (he : stepWord z = stepWord w)
    (hn : ¬ FiniteBad z) : (safeFilter B).accepts z := by
  exact (safeFilter_accepts B z).mpr
    ⟨same_image_predecessor_accepted M B hc hB w z hw hz ha he, hn⟩

/-- Finite original Closed/Safe invariants have a finite Closed/Safe
predecessor extension, with current safety explicitly retained. -/
theorem original_safe_preimage_normal_form {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Word)) :
    ∃ Q : Nat, ∃ C : DFA Q,
      Closed C ∧ Safe C ∧ C.accepts (⟨[7], some 18⟩ : Word) ∧
      (∀ w : Word, C.accepts w ↔
        Ready w ∧ ¬ FiniteBad w ∧ M.accepts (stepWord w)) ∧
      (∀ w : Word, Ready w → M.accepts w → C.accepts w) ∧
      (∀ w z : Word, Ready w → Ready z → M.accepts w →
        stepWord z = stepWord w → ¬ FiniteBad z → C.accepts z) := by
  obtain ⟨K, B, hB⟩ := exists_step_preimage N M
  refine ⟨K * 6, safeFilter B, safeFilter_closed M B hc hs hB,
    safeFilter_safe B, ?_, ?_, ?_, ?_⟩
  · exact original_ready_word_included M B hc hs hB _
      (by decide : Ready (⟨[7], some 18⟩ : Word)) hseed
  · intro w
    exact safeFilter_exact M B hB w
  · intro w hr ha
    exact original_ready_word_included M B hc hs hB w hr ha
  · intro w z hw hz ha he hn
    exact same_image_safe_alternative_accepted M B hc hB w z hw hz ha he hn

#print axioms safeFilter_accepts
#print axioms safeFilter_exact
#print axioms safeFilter_closed
#print axioms safeFilter_safe
#print axioms original_ready_word_included
#print axioms same_image_safe_alternative_accepted
#print axioms original_safe_preimage_normal_form

end P196.OriginalForwardImage.SafePreimage
