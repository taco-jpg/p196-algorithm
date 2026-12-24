import P196.Direct196History010.Profiles
import P196.Direct196History010.Canonical
import P196.Direct196History010.OuterNine
import P196.Direct196Nongrowth.LocalGrammar

/-! Exact original-source criterion for a 010 carry history. The inherited
mixed-overflow grammar is pulled back through the SAME nongrowth step.
Its isolated neutral cells are replaced by explicit source triples and
their four actual shared carry states. Every physical column is retained.
-/
namespace Direct196History010

open DecimalDigits FoldedDecimal NormalizationBridge Lychrel196
open P196.Agent9.InverseFibers PaperCompanionRuns Direct196Nongrowth

def SourceCriterion (q : Nat → Nat) (L : Nat) (ha : Admissible L q) : Prop :=
  10 ≤ nextColumns q L 0 ∧
  (∀ i, 0 < i → i < L →
    nextColumns q L (i - 1) ≠ 9 → nextColumns q L i ≠ 9 →
    base (nextColumns q L (i - 1)) + base (nextColumns q L i) ≤ 9) ∧
  (∀ i, 0 < i → i + 1 < L → nextColumns q L i = 9 →
    SourceTriple q L ha.2.2.1 (i - 1) (by omega) ∨
      (9 ≤ nextColumns q L (i - 1) ∧ 9 ≤ nextColumns q L (i + 1)))

theorem source_criterion_iff_local (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 0) :
    SourceCriterion q L ha ↔ LocalSmallGrammar (nextColumns q L) L := by
  constructor
  · rintro ⟨hhead, hadj, hsource⟩
    refine ⟨hhead, hadj, ?_⟩
    intro i hi hiL h9
    rcases hsource i hi hiL h9 with h | h
    · left
      have hx := (actual_zero_nine_zero_iff q L ha.2.2.1 ha.2.2.2.1
        hc (i - 1) (by omega)).mpr h
      have he : i - 1 + 2 = i + 1 := by omega
      exact ⟨hx.1, by simpa only [he] using hx.2.2⟩
    · exact Or.inr h
  · rintro ⟨hhead, hadj, hlocal⟩
    refine ⟨hhead, hadj, ?_⟩
    intro i hi hiL h9
    rcases hlocal i hi hiL h9 with h | h
    · left
      apply (actual_zero_nine_zero_iff q L ha.2.2.1 ha.2.2.2.1
        hc (i - 1) (by omega)).mp
      have he1 : i - 1 + 1 = i := by omega
      have he2 : i - 1 + 2 = i + 1 := by omega
      exact ⟨h.1, by simpa only [he1] using h9,
        by simpa only [he2] using h.2⟩
    · exact Or.inr h

theorem two_step_small_iff_source (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc0 : carry q L = 0)
    (hc1 : carry (nextColumns q L) L = 1) :
    (∀ j, j < L + 1 → nextColumns (nextColumns q L) L j ≤ 9) ↔
      SourceCriterion q L ha := by
  have ha1 : Admissible L (nextColumns q L) := by
    simpa only [nextWidth, hc0, if_true] using admissible_next q L ha
  exact (overflow_small_iff_local (nextColumns q L) L ha1 hc1).trans
    (source_criterion_iff_local q L ha hc0).symm

theorem canonical_010_iff_source (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 1)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0) :
    Palindrome (step (step (step n))) ↔
      SourceCriterion (columnSum d L) L (canonical_admissible n d L hcan) :=
  (canonical_010_small_iff n d L hcan hc0 hc1 hc2).trans
    (two_step_small_iff_source _ _ (canonical_admissible n d L hcan) hc0 hc1)

theorem actual196_010_iff_source (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 0)
    (hc1 : carry (nextColumns (columnSum d L) L) L = 1)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) L) (L + 1) = 0) :
    Palindrome (orbit 196 (t + 3)) ↔
      SourceCriterion (columnSum d L) L
        (canonical_admissible (orbit 196 t) d L hcan) := by
  simpa only [show t + 3 = ((t + 1) + 1) + 1 by omega, orbit] using
    canonical_010_iff_source (orbit 196 t) d L hcan hc0 hc1 hc2

end Direct196History010
