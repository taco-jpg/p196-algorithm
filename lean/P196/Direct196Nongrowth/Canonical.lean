import P196.Direct196Nongrowth.LocalGrammar

/-!
The mixed source grammar characterizes the actual second ordinary output
after an overflowing first step. No assumption is made on the second carry,
and no claim is made that the second output is the first palindrome.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
  OverflowCarryNormalization Lychrel196

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Exact ordinary second-output criterion after an actual first overflow.
The intermediate outer pair is at most ten, so the separate overflow-
palindrome pattern, which requires outer coefficient eleven, cannot occur. -/
theorem canonical_second_palindrome_iff_mixed (n : Nat) (d q : Nat → Nat)
    (L : Nat) (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i)
    (hover : carry q L = 1) :
    Palindrome (orbit n 2) ↔ MixedSmallGrammar q L := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d q L 1 hcan hrep
  change Canonical (orbit n 1) e (nextWidth q L) at he
  change ∀ i, i < nextWidth q L →
    columnSum e (nextWidth q L) i = nextColumns q L i at her
  have hw : nextWidth q L = L + 1 := by
    simp only [nextWidth, hover, Nat.one_ne_zero, if_false]
  rw [hw] at he her
  have houter : nextColumns q L 0 ≤ 10 := by
    rw [next_overflow_zero q L ha hover]
    have hm : q 0 % 10 < 10 := Nat.mod_lt _ (by decide)
    omega
  have hsmall_iff : Palindrome (orbit n 2) ↔
      ∀ i, i < L + 1 → nextColumns q L i ≤ 9 := by
    change Palindrome (step (orbit n 1)) ↔ _
    rw [← he.2.2.2]
    constructor
    · intro hp
      rcases (step_palindrome_iff e (L + 1) he.1 he.2.1 he.2.2.1).mp hp with
        hsmall | hspecial
      · intro i hi
        rw [← her i hi]
        exact hsmall i hi
      · have hs := hspecial.1
        rw [her 0 (by omega)] at hs
        omega
    · intro hsmall
      apply (step_palindrome_iff e (L + 1) he.1 he.2.1 he.2.2.1).mpr
      exact Or.inl (fun i hi => by rw [her i hi]; exact hsmall i hi)
  exact hsmall_iff.trans (overflow_small_iff q L ha hover)

/-- The same complete ordinary second-output criterion in the equivalent
source grammar using only the head, adjacent pairs, and centered triples. -/
theorem canonical_second_palindrome_iff_local (n : Nat) (d q : Nat → Nat)
    (L : Nat) (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i)
    (hover : carry q L = 1) :
    Palindrome (orbit n 2) ↔ LocalSmallGrammar q L := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  exact (canonical_second_palindrome_iff_mixed n d q L hcan hrep hover).trans
    (mixed_iff_local q L ha)

/-- A carry-free source-language characterization of the joint event:
the first ordinary addition overflows and the second output is palindromic. -/
theorem canonical_overflow_second_palindrome_iff_local
    (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    (carry q L = 1 ∧ Palindrome (orbit n 2)) ↔ LocalSmallGrammar q L := by
  constructor
  · rintro ⟨hover, hpal⟩
    exact (canonical_second_palindrome_iff_local n d q L hcan hrep hover).mp hpal
  · intro hgrammar
    have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
      (NormalizationBridge.canonical_admissible n d L hcan) hrep
    have htop := carry_top q L ha
    have hbit := carry_bounded q L ha.2.2.1 L (by omega)
    have hhead : 10 ≤ q 0 := hgrammar.1
    have hover : carry q L = 1 := by omega
    exact ⟨hover,
      (canonical_second_palindrome_iff_local n d q L hcan hrep hover).mpr hgrammar⟩

#print axioms canonical_second_palindrome_iff_mixed
#print axioms canonical_second_palindrome_iff_local
#print axioms canonical_overflow_second_palindrome_iff_local

end Direct196Nongrowth
