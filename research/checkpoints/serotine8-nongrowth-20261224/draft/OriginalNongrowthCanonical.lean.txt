import P196.Direct196Nongrowth.OriginalNongrowthGrammar
import P196.Direct196Nongrowth.Canonical

/-!
# Canonical exactness of the complete original-source 010 grammar

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

The supplied original coefficient word represents the same canonical
ordinary integer throughout. A zero first carry derives the unchanged
physical successor width. The accepted local second-output criterion
then characterizes the actual overflowing second addition and the
ordinary third-output palindrome.

The final adapter binds two supplied canonical rows to the actual 196
clocks t-2 and t-1. It derives their common width under the left-hand
nongrowth hypothesis. Neither first-hit minimality nor absence of any
earlier palindrome is asserted. Width one remains included.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact source criterion for a nongrowing first addition, an overflowing
second addition, and a palindromic third ordinary output. -/
theorem canonical_nongrowth_then_overflow_third_palindrome_iff_original
    (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hd : Canonical n d L)
    (hq : ∀ i, i < L → columnSum d L i = q i) :
    (carry q L = 0 ∧ carry (nextColumns q L) L = 1 ∧
      Palindrome (orbit n 3)) ↔ Original010Grammar q L := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hd) hq
  obtain ⟨e, he, her⟩ := iterPairs_representation n d q L 1 hd hq
  change Canonical (orbit n 1) e (nextWidth q L) at he
  change ∀ i, i < nextWidth q L →
    columnSum e (nextWidth q L) i = nextColumns q L i at her
  constructor
  · rintro ⟨hfirst, hsecond, hpal⟩
    have hw : nextWidth q L = L := by
      simp only [nextWidth, hfirst, if_true]
    rw [hw] at he her
    have hpal' : Palindrome (orbit (orbit n 1) 2) := by
      rw [← LychrelCertificates.orbit_add]
      exact hpal
    have hgrammar :=
      (canonical_overflow_second_palindrome_iff_local
        (orbit n 1) e (nextColumns q L) L he her).mp ⟨hsecond, hpal'⟩
    exact (nongrowth_successor_local_iff_original q L ha).mp
      ⟨hfirst, hgrammar⟩
  · intro hsource
    obtain ⟨hfirst, hgrammar⟩ :=
      (nongrowth_successor_local_iff_original q L ha).mpr hsource
    have hw : nextWidth q L = L := by
      simp only [nextWidth, hfirst, if_true]
    rw [hw] at he her
    obtain ⟨hsecond, hthird⟩ :=
      (canonical_overflow_second_palindrome_iff_local
        (orbit n 1) e (nextColumns q L) L he her).mpr hgrammar
    rw [← LychrelCertificates.orbit_add] at hthird
    exact ⟨hfirst, hsecond, hthird⟩

/-- The exact 010 criterion at every supplied canonical representation of
the original 196 orbit, with the actual target at time t+3. -/
theorem actual196_nongrowth_then_overflow_third_palindrome_iff_original
    (t : Nat) (d q : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hq : ∀ i, i < L → columnSum d L i = q i) :
    (carry q L = 0 ∧ carry (nextColumns q L) L = 1 ∧
      Palindrome (orbit 196 (t + 3))) ↔ Original010Grammar q L := by
  have h := canonical_nongrowth_then_overflow_third_palindrome_iff_original
    (orbit 196 t) d q L hd hq
  rw [← LychrelCertificates.orbit_add] at h
  exact h

/-- At the supplied actual one-step entry clock, the earlier source is
nongrowing exactly when its own complete word satisfies the 010 grammar.
The later overflowing canonical word is identified by ordinary width
and digit uniqueness, without choosing independent carry ports. -/
theorem one_entry_nongrowth_iff_original
    (t U W : Nat) (h g : Nat → Nat)
    (ht : 2 ≤ t)
    (hh : Canonical (orbit 196 (t - 2)) h U)
    (hg : Canonical (orbit 196 (t - 1)) g W)
    (hnext : carry (columnSum g W) W = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    carry (columnSum h U) U = 0 ↔
      Original010Grammar (columnSum h U) U := by
  have htime : t - 2 + 3 = t + 1 := by omega
  have hcriterion := actual196_nongrowth_then_overflow_third_palindrome_iff_original
    (t - 2) h (columnSum h U) U hh (fun _ _ => rfl)
  rw [htime] at hcriterion
  constructor
  · intro hprevious
    obtain ⟨e, he, her⟩ := iterPairs_representation
      (orbit 196 (t - 2)) h (columnSum h U) U 1 hh (fun _ _ => rfl)
    change Canonical (orbit (orbit 196 (t - 2)) 1) e
      (nextWidth (columnSum h U) U) at he
    change ∀ i, i < nextWidth (columnSum h U) U →
      columnSum e (nextWidth (columnSum h U) U) i =
        nextColumns (columnSum h U) U i at her
    have hw : nextWidth (columnSum h U) U = U := by
      simp only [nextWidth, hprevious, if_true]
    rw [hw] at he her
    have htimeOne : t - 2 + 1 = t - 1 := by omega
    rw [← LychrelCertificates.orbit_add, htimeOne] at he
    have hwidth : U = W :=
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 (t - 1)) e U he).symm.trans
      (DecimalQuantitativeMass.decimalLength_of_canonical
        (orbit 196 (t - 1)) g W hg)
    subst W
    have hdigits : ∀ i, i < U → e i = g i :=
      DecimalDigits.value_injective e g U he.2.1 hg.2.1
        (he.2.2.2.trans hg.2.2.2.symm)
    have hcolumns : ∀ i, i < U →
        nextColumns (columnSum h U) U i = columnSum g U i := by
      intro i hi
      calc
        nextColumns (columnSum h U) U i = columnSum e U i := (her i hi).symm
        _ = columnSum g U i := by
          simp only [columnSum, reflected]
          rw [hdigits i hi, hdigits (U - 1 - i) (by omega)]
    have hsecond : carry (nextColumns (columnSum h U) U) U = 1 :=
      (carry_congr_upto (nextColumns (columnSum h U) U)
        (columnSum g U) U hcolumns U (Nat.le_refl U)).trans hnext
    exact hcriterion.mp ⟨hprevious, hsecond, hpal⟩
  · intro hgrammar
    exact (hcriterion.mpr hgrammar).1

#print axioms canonical_nongrowth_then_overflow_third_palindrome_iff_original
#print axioms actual196_nongrowth_then_overflow_third_palindrome_iff_original
#print axioms one_entry_nongrowth_iff_original

end Direct196Nongrowth
