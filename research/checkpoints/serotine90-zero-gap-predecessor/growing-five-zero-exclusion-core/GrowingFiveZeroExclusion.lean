import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! A growing reverse-and-add step cannot have output pair-prefix [5,0].
The canonical theorem retains the supplied predecessor and output witnesses.
This module asserts no occurrence or exclusion of a nongrowing [5,0] prefix. -/

namespace Direct196Nongrowth.GrowingFiveZeroExclusion

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
  DecimalZeroGap

private theorem two_room (L : Nat) (hL : 2 ≤ L) :
    1 < L ∧ 1 ≤ L ∧ 1 < L + 1 := by
  omega

private theorem bit_one_of_nonzero (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) :
    c = 1 := by
  omega

private theorem scalar_five_zero_impossible (x c b : Nat)
    (_hx : x ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1)
    (hOuter : 5 + 10 * c = x + 1) (hBack : 10 = x + b) : False := by
  have hCases : c = 0 ∨ c = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem current_width_split (L : Nat) (hL : 2 ≤ L) :
    L = 2 ∨ 3 ≤ L := by
  omega

private theorem predecessor_room (M L : Nat) (hL : 3 ≤ L)
    (hWidth : M = L ∨ M + 1 = L) : 2 ≤ M := by
  omega

private theorem previous_time (t : Nat) (ht : 1 ≤ t) : t - 1 + 1 = t := by
  omega

/-- Raw admissible predecessor exclusion of growth for output prefix [5,0]. -/
theorem five_zero_output_nongrowing
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 2 ≤ L)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 0) :
    carry q L = 0 := by
  by_cases hZero : carry q L = 0
  · exact hZero
  · have hGrow : carry q L = 1 :=
      bit_one_of_nonzero (carry q L)
        (carry_bounded q L hq.2.2.1 L (Nat.le_refl L)) hZero
    have hRoom := two_room L hL
    have hNextZero := next_zero_overflow q L 1 hq.1 hGrow hRoom.2.2 h1
    have hBackZero : backOutput q L 0 = 0 := by
      simpa only [Nat.sub_self] using hNextZero.2.2.2
    have hBackTop : backCarry q L 0 = 1 := by
      simpa only [backCarry, Nat.sub_zero] using hGrow
    have hBack : 10 = q 0 + backCarry q L 1 := by
      simpa only [hBackZero, hBackTop, Nat.zero_add, Nat.mul_one] using
        (back_column_equation q L 0 hq.2.2.2.1 hq.1)
    have hOuter : 5 + 10 * carry q 1 = q 0 + 1 := by
      simpa only [h0] using (next_column_overflow_outer q L hq.1 hGrow)
    exact False.elim (scalar_five_zero_impossible (q 0) (carry q 1)
      (backCarry q L 1) (hq.2.2.1 0 hq.1)
      (carry_bounded q L hq.2.2.1 1 hRoom.2.1)
      (backCarry_bounded q L 1 hq.2.2.1) hOuter hBack)

/-- Exact supplied-witness transport, including the small current-width case.
Only the existing time hypothesis t >= 1 is needed; no seed or guard premise
is added. The full output map remains at the supplied current width. -/
theorem canonical_five_zero_predecessor_nongrowing
    (n t : Nat) (ht : 1 ≤ t)
    (m l : Nat → Nat) (M L : Nat)
    (hm : Canonical (orbit n (t - 1)) m M)
    (hl : Canonical (orbit n t) l L)
    (hL : 2 ≤ L)
    (h0 : columnSum l L 0 = 5) (h1 : columnSum l L 1 = 0) :
    3 ≤ L ∧ 3 ≤ M ∧ carry (columnSum m M) M = 0 ∧ M = L ∧
      (∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i) := by
  have hOutput := NormalizationBridge.canonical_admissible (orbit n t) l L hl
  have hLThree : 3 ≤ L := by
    rcases current_width_split L hL with hTwo | hThree
    · subst L
      have hMirror : columnSum l 2 0 = columnSum l 2 1 := by
        simpa using (hOutput.2.2.2.1 0 hOutput.1)
      rw [h0, h1] at hMirror
      cases hMirror
    · exact hThree
  have hStep : step (orbit n (t - 1)) = orbit n t := by
    change orbit n (t - 1 + 1) = orbit n t
    rw [previous_time t ht]
  have hlStep : Canonical (step (orbit n (t - 1))) l L := by
    rw [hStep]
    exact hl
  obtain ⟨d, hd, hRepresentation⟩ :=
    representation_next (orbit n (t - 1)) m (columnSum m M) M hm
      (fun _ _ => rfl)
  obtain ⟨hWidth, hSame⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit n (t - 1))) d l (nextWidth (columnSum m M) M) L hd hlStep
  have hMap : ∀ i, i < L →
      nextColumns (columnSum m M) M i = columnSum l L i := by
    intro i hi
    have hiNext : i < nextWidth (columnSum m M) M := by
      rw [hWidth]
      exact hi
    exact (hRepresentation i hiNext).symm.trans (hSame i hiNext)
  have hWidthCases : M = L ∨ M + 1 = L := by
    by_cases hCarry : carry (columnSum m M) M = 0
    · left
      simpa only [nextWidth, hCarry, if_true] using hWidth
    · right
      simpa only [nextWidth, hCarry, if_false] using hWidth
  have hMTwo : 2 ≤ M := predecessor_room M L hLThree hWidthCases
  have hInput := NormalizationBridge.canonical_admissible (orbit n (t - 1)) m M hm
  have hZero : carry (columnSum m M) M = 0 :=
    five_zero_output_nongrowing (columnSum m M) M hInput hMTwo
      ((hMap 0 hOutput.1).trans h0) ((hMap 1 (two_room L hL).1).trans h1)
  have hSameWidth : M = L := by
    simpa only [nextWidth, hZero, if_true] using hWidth
  have hMThree : 3 ≤ M := by
    rw [hSameWidth]
    exact hLThree
  exact ⟨hLThree, hMThree, hZero, hSameWidth, hMap⟩

end Direct196Nongrowth.GrowingFiveZeroExclusion
