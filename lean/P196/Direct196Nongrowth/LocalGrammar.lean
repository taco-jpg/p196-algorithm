import P196.Direct196Nongrowth.MixedGrammar

/-! The complete mixed-source language is determined by the exterior
coefficient, adjacent nonnine pairs, and triples centered at nine. -/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

/-- Every condition refers to actual positions of the same complete word.
The nine condition is imposed only where both neighbors are in range. -/
def LocalSmallGrammar (q : Nat → Nat) (L : Nat) : Prop :=
  10 ≤ q 0 ∧
  (∀ i, 0 < i → i < L → q (i - 1) ≠ 9 → q i ≠ 9 →
    base (q (i - 1)) + base (q i) ≤ 9) ∧
  (∀ i, 0 < i → i + 1 < L → q i = 9 →
    (q (i - 1) = 0 ∧ q (i + 1) = 0) ∨
      (9 ≤ q (i - 1) ∧ 9 ≤ q (i + 1)))

/-- Maximal neutral runs can be eliminated from the exact grammar without
bounding their lengths or dropping the original admissibility conditions. -/
theorem mixed_iff_local (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    MixedSmallGrammar q L ↔ LocalSmallGrammar q L := by
  constructor
  · rintro ⟨hhead, hadj, hruns⟩
    refine ⟨hhead, hadj, ?_⟩
    intro i hip hiL hqi
    obtain ⟨a, b, hr, hai, hib⟩ := maximal_run_exists q L 9 i (by omega) hqi
    rcases hruns a b hr with hhigh | ⟨hlen, hzeroLeft, hzeroRight⟩
    · right
      constructor
      · by_cases he : i = a
        · rw [he]
          omega
        · have hv := hr.2.2.1 (i - 1) (by omega) (by omega)
          omega
      · by_cases he : i + 1 = b
        · rw [he]
          omega
        · have hv := hr.2.2.1 (i + 1) (by omega) (by omega)
          omega
    · have he : i = a := by omega
      left
      constructor
      · simpa only [he] using hzeroLeft
      · rw [he, ← hlen]
        exact hzeroRight
  · rintro ⟨hhead, hadj, hlocal⟩
    refine ⟨hhead, hadj, ?_⟩
    intro a b hr
    obtain ⟨hal, hbr⟩ := nine_run_internal_of_high_head q L a b ha hhead hr
    have hab := hr.1
    have hnonLeft : q (a - 1) ≠ 9 := hr.2.2.2.1.resolve_left (by omega)
    have hnonRight : q b ≠ 9 := hr.2.2.2.2.resolve_left (by omega)
    have hfirst : q a = 9 := hr.2.2.1 a (by omega) hab
    by_cases hlen : b = a + 1
    · have hends := hlocal a hal (by omega) hfirst
      rw [← hlen] at hends
      rcases hends with hzero | hhigh
      · exact Or.inr ⟨hlen, hzero⟩
      · exact Or.inl ⟨by omega, by omega⟩
    · have hsize : a + 1 < b := by omega
      have hsecond : q (a + 1) = 9 := hr.2.2.1 (a + 1) (by omega) hsize
      have hleft : 10 ≤ q (a - 1) := by
        rcases hlocal a hal (by omega) hfirst with hzero | hhigh
        · omega
        · omega
      have hlast : q (b - 1) = 9 := hr.2.2.1 (b - 1) (by omega) (by omega)
      have hpenultimate : q (b - 1 - 1) = 9 :=
        hr.2.2.1 (b - 1 - 1) (by omega) (by omega)
      have hrightEnds := hlocal (b - 1) (by omega) (by omega) hlast
      rw [show b - 1 + 1 = b by omega] at hrightEnds
      have hright : 10 ≤ q b := by
        rcases hrightEnds with hzero | hhigh
        · omega
        · omega
      exact Or.inl ⟨hleft, hright⟩

/-- The complete overflowing successor is small exactly for the local
source language; the underlying map and physical width are unchanged. -/
theorem overflow_small_iff_local (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L = 1) :
    (∀ i, i < L + 1 → nextColumns q L i ≤ 9) ↔
      LocalSmallGrammar q L :=
  (overflow_small_iff q L ha hg).trans (mixed_iff_local q L ha)

#print axioms Direct196Nongrowth.mixed_iff_local
#print axioms Direct196Nongrowth.overflow_small_iff_local

end Direct196Nongrowth
