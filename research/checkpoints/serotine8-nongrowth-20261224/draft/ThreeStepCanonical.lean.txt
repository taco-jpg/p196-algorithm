import P196.Direct196Nongrowth.Canonical
import P196.Direct196Nongrowth.TwoOverflowPrefix

/-!
Necessary initial pair coefficients for three ordinary additions whose
first two steps overflow and whose third output is palindromic.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
  OverflowCarryNormalization Lychrel196

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Two actual overflowing additions followed by a palindromic third
output force the initial pair word to begin with nine and a high coefficient. -/
theorem canonical_two_overflows_third_palindrome_prefix
    (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i)
    (hover : carry q L = 1)
    (hsecond : carry (nextColumns q L) (L + 1) = 1)
    (hpal : Palindrome (orbit n 3)) :
    1 < L ∧ q 0 = 9 ∧ 10 ≤ q 1 := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d q L 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth q L) at he
  change ∀ i, i < nextWidth q L →
    columnSum e (nextWidth q L) i = nextColumns q L i at her
  have hw : nextWidth q L = L + 1 := by
    simp only [nextWidth, hover, Nat.one_ne_zero, if_false]
  rw [hw] at he her
  have hpal' : Palindrome (orbit (orbit n 1) 2) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  have hg : LocalSmallGrammar (nextColumns q L) (L + 1) :=
    (canonical_second_palindrome_iff_local (orbit n 1) e
      (nextColumns q L) (L + 1) he her hsecond).mp hpal'
  exact overflow_before_small_grammar_prefix q L ha hover hg

#print axioms canonical_two_overflows_third_palindrome_prefix

end Direct196Nongrowth
