import P196.Actual196NongrowthAdjacency.TwoNongrowthPrefix
import P196.Actual196NongrowthAdjacency.TwoNongrowthAncestry
import P196.Actual196NongrowthAdjacency.IncomingNineParity
import P196.Actual196NongrowthAdjacency.Incoming1000NineBoundary

/-! Same-history 001000 adapter, pending native acceptance.
The six updates and every width/carry refer to the same original input. -/
namespace P196.Actual196NongrowthAdjacency.TwoNongrowthBeforeNine

open DecimalDigits FoldedDecimal Lychrel196
open TwoNongrowthPrefix IncomingNineParity

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem second_admissible (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u)
    (h0 : carry u L = 0)
    (h1 : carry (nextColumns u L) L = 0) :
    Admissible L (secondColumns u L) := by
  have ht : Admissible L (nextColumns u L) := by
    simpa only [nextWidth, h0, if_true] using
      NormalizationBridge.admissible_next u L hu
  simpa only [nextWidth, h1, if_true, secondColumns] using
    NormalizationBridge.admissible_next (nextColumns u L) L ht

/-- Only the first two nines are needed; no central geometry is assumed. -/
theorem two_nongrowth_before_two_nines (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L)
    (hz0 : carry u L = 0)
    (hz1 : carry (nextColumns u L) L = 0)
    (hg : carry (secondColumns u L) L = 1)
    (houter : nextColumns (secondColumns u L) L 0 = 1)
    (h9 : ∀ j, j < 2 → nextColumns (secondColumns u L) L (j+1) = 9) :
    Prefix u := by
  have hq := second_admissible u L hu hz0 hz1
  have hq0 := original_outer_ten (secondColumns u L) L hq hg houter
  have hn : ∀ i, 1 ≤ i → i ≤ 2 →
      nextColumns (secondColumns u L) L i = 9 := by
    intro i hi hi2
    have heq : i = (i-1)+1 := by omega
    rw [heq]
    exact h9 (i-1) (by omega)
  have halt := original_prefix_alternates (secondColumns u L) L 2 hq hg
    (by omega) houter hn
  have hq1 : secondColumns u L 1 = 8 ∨ secondColumns u L 1 = 17 := by
    simpa [Alternates, EightClass] using halt 1 (by decide)
  have hq2 : secondColumns u L 2 = 1 ∨ secondColumns u L 2 = 10 := by
    simpa [Alternates, OneClass] using halt 2 (by decide)
  exact two_nongrowth_prefix u L hu hL hz0 hz1 hq0 hq1 hq2

private theorem canonical_second_columns (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (h0 : carry (columnSum d L) L = 0)
    (h1 : carry (nextColumns (columnSum d L) L) L = 0) :
    ∃ e, Canonical (step (step n)) e L ∧
      columnSum e L = secondColumns (columnSum d L) L := by
  let d1 := DecimalDigits.output (columnSum d L)
  let d2 := DecimalDigits.output (nextColumns (columnSum d L) L)
  have hcan1 : Canonical (step n) d1 L :=
    canonical_next_no_overflow n d L hcan h0
  have hq1 : nextColumns (columnSum d L) L = columnSum d1 L := by
    funext i
    exact if_pos h0
  have h1' : carry (columnSum d1 L) L = 0 := by
    simpa only [hq1] using h1
  have hcan2 : Canonical (step (step n)) d2 L := by
    have hh := canonical_next_no_overflow (step n) d1 L hcan1 h1'
    simpa only [← hq1] using hh
  refine ⟨d2, hcan2, ?_⟩
  funext i
  symm
  exact if_pos h1

theorem canonical_001000_prefix (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (secondColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (secondColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (secondColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (secondColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (step (step (step (step (step (step n)))))))
    (h9 : ∀ j, j < 2 → nextColumns (secondColumns (columnSum d L) L) L (j+1) = 9) :
    Prefix (columnSum d L) := by
  obtain ⟨e, he, heq⟩ := canonical_second_columns n d L hcan hz0 hz1
  have hb := Incoming1000NineBoundary.canonical1000_nine_boundary
    (step (step n)) e L he
    (by simpa only [heq] using hg)
    (by simpa only [heq] using h0)
    (by simpa only [heq] using h1)
    (by simpa only [heq] using h2) hpal 2 (by decide) (by omega)
    (by simpa only [heq] using h9)
  have houter : nextColumns (secondColumns (columnSum d L) L) L 0 = 1 := by
    simpa only [heq] using hb.2.1
  exact two_nongrowth_before_two_nines (columnSum d L) L
    (NormalizationBridge.canonical_admissible n d L hcan) hL hz0 hz1
    hg houter h9

/-- The literal six-step clock starts at the same actual196 iterate.
This conclusion can be combined with a preceding-iterate obstruction. -/
theorem actual196_001000_prefix (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (secondColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (secondColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (secondColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (secondColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (hpal : Palindrome (orbit 196 (t+6)))
    (h9 : ∀ j, j < 2 → nextColumns (secondColumns (columnSum d L) L) L (j+1) = 9) :
    Prefix (columnSum d L) := by
  apply canonical_001000_prefix (orbit 196 t) d L hcan hL hz0 hz1
    hg h0 h1 h2 ?_ h9
  simpa only [show t+6 = (((((t+1)+1)+1)+1)+1)+1 by omega, orbit] using hpal

/-- The exact 001000 history with two first postgrowth nines cannot
end in a palindrome on the actual196 orbit. Initial times reuse the
already verified original bound through100. -/
theorem actual196_001000_excludes_palindrome
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L) (hL : 3 ≤ L)
    (hz0 : carry (columnSum d L) L = 0)
    (hz1 : carry (nextColumns (columnSum d L) L) L = 0)
    (hg : carry (secondColumns (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (secondColumns (columnSum d L) L) L) (L+1) = 0)
    (h1 : carry (nextColumns (nextColumns (secondColumns (columnSum d L) L) L)
      (L+1)) (L+1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns
      (secondColumns (columnSum d L) L) L) (L+1)) (L+1)) (L+1) = 0)
    (h9 : ∀ j, j < 2 → nextColumns (secondColumns (columnSum d L) L) L (j+1) = 9) :
    ¬ Palindrome (orbit 196 (t+6)) := by
  intro hpal
  by_cases ht : 2 ≤ t
  · have hp := actual196_001000_prefix t d L hcan hL hz0 hz1 hg h0 h1 h2 hpal h9
    obtain ⟨hzero, hfirst, hsecond⟩ := prefix_bounds (columnSum d L) hp
    exact TwoNongrowthAncestry.numeric_after_two_coarse_prefix_impossible
      196 t (by decide) ht d L hcan ⟨hL, hzero, hfirst, hsecond⟩
  · exact Lychrel196.no_palindrome_through_100 (t+6) (by omega) hpal

#print axioms two_nongrowth_before_two_nines
#print axioms canonical_001000_prefix
#print axioms actual196_001000_prefix
#print axioms actual196_001000_excludes_palindrome
end P196.Actual196NongrowthAdjacency.TwoNongrowthBeforeNine
