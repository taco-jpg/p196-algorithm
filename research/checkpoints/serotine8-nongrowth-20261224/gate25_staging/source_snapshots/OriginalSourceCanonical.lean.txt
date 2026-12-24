import P196.Direct196Nongrowth.OriginalSourceGrammar
import P196.Direct196Nongrowth.CanonicalAncestry

/-!
# Canonical exactness of the complete original-source 110 grammar

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

Every coefficient word represents the same original canonical integer.
The successor representation is obtained from `iterPairs_representation`
at time one, with its width derived from the actual first carry. The
source grammar implies both first carries; neither is a reverse-direction
premise. The clock-specialized endpoint refers to `orbit 196 t` and its
actual third later output, without asserting entry into this grammar.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
  OverflowCarryNormalization Lychrel196

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact original-source criterion for two actual overflowing additions
followed by a palindromic third ordinary output. -/
theorem canonical_two_overflows_third_palindrome_iff_original
    (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    (carry q L = 1 ∧ carry (nextColumns q L) (L + 1) = 1 ∧
      Palindrome (orbit n 3)) ↔ Original110Grammar q L := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  constructor
  · rintro ⟨hfirst, hsecond, hpal⟩
    have hgrammar := canonical_two_overflows_third_palindrome_grammar
      n d q L hcan hrep hfirst hsecond hpal
    exact (overflow_successor_local_iff_original q L ha).mp ⟨hfirst, hgrammar⟩
  · intro hsource
    obtain ⟨hfirst, hgrammar⟩ :=
      (overflow_successor_local_iff_original q L ha).mpr hsource
    obtain ⟨e, he, her⟩ := iterPairs_representation n d q L 1 hcan hrep
    change Canonical (orbit n 1) e (nextWidth q L) at he
    change ∀ i, i < nextWidth q L →
      columnSum e (nextWidth q L) i = nextColumns q L i at her
    have hw : nextWidth q L = L + 1 := by
      simp only [nextWidth, hfirst, Nat.one_ne_zero, if_false]
    rw [hw] at he her
    obtain ⟨hsecond, hthird⟩ :=
      (canonical_overflow_second_palindrome_iff_local (orbit n 1) e
        (nextColumns q L) (L + 1) he her).mpr hgrammar
    rw [← LychrelCertificates.orbit_add] at hthird
    exact ⟨hfirst, hsecond, hthird⟩

/-- The exact criterion at every actual clock of the 196 orbit. The
representation belongs to the original integer `orbit 196 t`; the target
is the actual output at `t+3`, not a separately realized admissible word. -/
theorem actual196_two_overflows_third_palindrome_iff_original
    (t : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    (carry q L = 1 ∧ carry (nextColumns q L) (L + 1) = 1 ∧
      Palindrome (orbit 196 (t + 3))) ↔ Original110Grammar q L := by
  have h := canonical_two_overflows_third_palindrome_iff_original
    (orbit 196 t) d q L hcan hrep
  rw [← LychrelCertificates.orbit_add] at h
  exact h

/-- Membership makes the first and second ordinary outputs nonpalindromic.
The first-step alternatives are excluded by the original high second
coefficient and original head nine. The accepted second-step criterion
would require an original head at least ten, also impossible here. -/
theorem canonical_original_first_two_not_palindromes
    (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i)
    (hsource : Original110Grammar q L) :
    ¬ Palindrome (orbit n 1) ∧ ¬ Palindrome (orbit n 2) := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  have hL : 2 ≤ L := hsource.1
  have hhead : q 0 = 9 := hsource.2.1
  have hone : 10 ≤ q 1 := hsource.2.2.1
  have hfirst : carry q L = 1 :=
    ((overflow_successor_local_iff_original q L ha).mpr hsource).1
  constructor
  · intro hpal
    change Palindrome (step n) at hpal
    rw [← hcan.2.2.2] at hpal
    rcases (step_palindrome_iff d L hcan.1 hcan.2.1 hcan.2.2.1).mp hpal with
      hsmall | hspecial
    · have hsmallOne := hsmall 1 (by omega)
      rw [hrep 1 (by omega)] at hsmallOne
      omega
    · have hspecialHead := hspecial.1
      rw [hrep 0 hcan.1] at hspecialHead
      omega
  · intro hpal
    have hgrammar :=
      (canonical_second_palindrome_iff_local n d q L hcan hrep hfirst).mp hpal
    have hhigh := hgrammar.1
    omega

#print axioms canonical_two_overflows_third_palindrome_iff_original
#print axioms actual196_two_overflows_third_palindrome_iff_original
#print axioms canonical_original_first_two_not_palindromes

end Direct196Nongrowth
