import P196.Direct196Nongrowth.ThreeStepCanonical
import P196.Direct196Nongrowth.EighteenThird

/-!
Canonical transport for the actual ancestry of the extreme110 branch.
Every represented row is obtained from the same ordinary orbit.
No membership or all-time avoidance claim for196 is asserted.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
  OverflowCarryNormalization Lychrel196

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The complete successor grammar, with the ordinary third-output
palindrome hypothesis retained, for later actual-ancestry refinements. -/
theorem canonical_two_overflows_third_palindrome_grammar
    (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i)
    (hover : carry q L = 1)
    (hsecond : carry (nextColumns q L) (L + 1) = 1)
    (hpal : Palindrome (orbit n 3)) :
    LocalSmallGrammar (nextColumns q L) (L + 1) := by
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
  exact (canonical_second_palindrome_iff_local (orbit n 1) e
    (nextColumns q L) (L + 1) he her hsecond).mp hpal'

/-- A palindromic fourth ordinary output, with the second and third
additions overflowing and first-output second coefficient eighteen,
forces the entire incoming three-column constraint. The first addition's
overflow is a conclusion, not a premise. All rows share the same orbit. -/
theorem canonical_extreme_fourth_palindrome_ancestry
    (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hg : carry (nextColumns r L) (nextWidth r L) = 1)
    (hsecond : carry (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth r L + 1) = 1)
    (heighteen : nextColumns r L 1 = 18)
    (hpal : Palindrome (orbit n 4)) :
    3 ≤ L ∧ carry r L = 1 ∧ r 0 = 18 ∧ r 1 = 18 ∧
      nextColumns r L 2 = 10 ∧ (r 2 = 1 ∨ r 2 = 10) := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) r
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d r L 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth r L) at he
  change ∀ i, i < nextWidth r L →
    columnSum e (nextWidth r L) i = nextColumns r L i at her
  have hpal' : Palindrome (orbit (orbit n 1) 3) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  have hgrammar := canonical_two_overflows_third_palindrome_grammar
    (orbit n 1) e (nextColumns r L) (nextWidth r L) he her hg hsecond hpal'
  have haNext := NormalizationBridge.admissible_next r L ha
  have hwide := (overflow_before_small_grammar_eighteen_third
    (nextColumns r L) (nextWidth r L) haNext hg hgrammar heighteen).1
  have hL : 2 ≤ L := by
    simp only [nextWidth] at hwide
    split at hwide <;> omega
  exact incoming_nine_eighteen_grammar_third r L ha hL hg hgrammar heighteen

/-- The same restriction at every actual clock of the196 orbit. The
canonical source and complete pair representation are explicitly bound
to `orbit 196 t`; a freely chosen admissible surrogate is not substituted. -/
theorem actual196_extreme_fourth_palindrome_ancestry
    (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hg : carry (nextColumns r L) (nextWidth r L) = 1)
    (hsecond : carry (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth r L + 1) = 1)
    (heighteen : nextColumns r L 1 = 18)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    3 ≤ L ∧ carry r L = 1 ∧ r 0 = 18 ∧ r 1 = 18 ∧
      nextColumns r L 2 = 10 ∧ (r 2 = 1 ∨ r 2 = 10) := by
  have hpal' : Palindrome (orbit (orbit 196 t) 4) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  exact canonical_extreme_fourth_palindrome_ancestry
    (orbit 196 t) d r L hcan hrep hg hsecond heighteen hpal'

#print axioms canonical_two_overflows_third_palindrome_grammar
#print axioms canonical_extreme_fourth_palindrome_ancestry
#print axioms actual196_extreme_fourth_palindrome_ancestry

end Direct196Nongrowth
