import P196.Direct196Nongrowth.CanonicalAncestry
import P196.Direct196Nongrowth.IncomingEighteenPair

/-!
# Canonical five-output ancestry of the eighteen branch

The third and fourth additions overflow, the complete time-two paired
word has second coefficient eighteen, and the fifth ordinary output is
a palindrome. These hypotheses determine the first two actual carry
bits and the original nine-nine exterior with its reflected inner carry.

Every carry premise uses the actual width in iterPairs. All physical
lower bounds are conclusions of the existing canonical ancestry theorem.
This is a necessary-history statement, not a branch exclusion.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
  OverflowCarryNormalization Lychrel196

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The complete time-two word belongs to the same ordinary orbit as the
canonical source. Additions three and four overflow at their actual widths.
The first addition's nongrowth, the second addition's growth, and the
original physical width bound are derived rather than supplied. -/
theorem canonical_extreme_fifth_palindrome_ancestry
    (n : Nat) (d s : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = s i)
    (hthird : carry (iterPairs s L 2).2 (iterPairs s L 2).1 = 1)
    (hfourth : carry (iterPairs s L 3).2 (iterPairs s L 3).1 = 1)
    (heighteen : (iterPairs s L 2).2 1 = 18)
    (hpal : Palindrome (orbit n 5)) :
    3 ≤ L ∧ carry s L = 0 ∧
      carry (nextColumns s L) (nextWidth s L) = 1 ∧
      s 0 = 9 ∧ s 1 = 9 ∧ carry s (L - 2) = 0 := by
  let W : Nat := nextWidth s L
  let r : Nat → Nat := nextColumns s L
  let V : Nat := nextWidth r W
  let q : Nat → Nat := nextColumns r W
  change carry q V = 1 at hthird
  change carry (nextColumns q V) (nextWidth q V) = 1 at hfourth
  change q 1 = 18 at heighteen
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) s
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e, he, her⟩ := iterPairs_representation n d s L 1 hcan hrep
  change Canonical (orbit n 1) e W at he
  change ∀ i, i < W → columnSum e W i = r i at her
  have hVgrow : nextWidth q V = V + 1 := by
    simp only [nextWidth, hthird, Nat.one_ne_zero, if_false]
  have hfourth' : carry (nextColumns q V) (V + 1) = 1 := by
    simpa only [hVgrow] using hfourth
  have hpal' : Palindrome (orbit (orbit n 1) 4) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  obtain ⟨hwide, hgrowth, hr0, hr1, _, _⟩ :=
    canonical_extreme_fourth_palindrome_ancestry
      (orbit n 1) e r W he her hthird hfourth' heighteen hpal'
  have hWle : W ≤ L + 1 := by
    dsimp only [W, nextWidth]
    split <;> omega
  have hLtwo : 2 ≤ L := by omega
  obtain ⟨hzero, hs0, hs1, hinner⟩ :=
    incoming_eighteen_pair s L ha hLtwo hr0 hr1
  have hW : W = L := by
    simp only [W, nextWidth, hzero, if_true]
  have hLthree : 3 ≤ L := by
    simpa only [hW] using hwide
  exact ⟨hLthree, hzero, hgrowth, hs0, hs1, hinner⟩

/-- Conditional five-output ancestry at every actual clock of the 196
orbit, with the canonical digits and complete pair word bound to that
same clock. No occurrence of the hypotheses is asserted. -/
theorem actual196_extreme_fifth_palindrome_ancestry
    (t : Nat) (d s : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = s i)
    (hthird : carry (iterPairs s L 2).2 (iterPairs s L 2).1 = 1)
    (hfourth : carry (iterPairs s L 3).2 (iterPairs s L 3).1 = 1)
    (heighteen : (iterPairs s L 2).2 1 = 18)
    (hpal : Palindrome (orbit 196 (t + 5))) :
    3 ≤ L ∧ carry s L = 0 ∧
      carry (nextColumns s L) (nextWidth s L) = 1 ∧
      s 0 = 9 ∧ s 1 = 9 ∧ carry s (L - 2) = 0 := by
  have hpal' : Palindrome (orbit (orbit 196 t) 5) := by
    rw [← LychrelCertificates.orbit_add]
    exact hpal
  exact canonical_extreme_fifth_palindrome_ancestry
    (orbit 196 t) d s L hcan hrep hthird hfourth heighteen hpal'

#print axioms canonical_extreme_fifth_palindrome_ancestry
#print axioms actual196_extreme_fifth_palindrome_ancestry

end Direct196Nongrowth
