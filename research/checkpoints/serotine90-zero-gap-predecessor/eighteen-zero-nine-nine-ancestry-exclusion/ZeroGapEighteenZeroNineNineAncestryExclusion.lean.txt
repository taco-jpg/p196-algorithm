import P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases
import P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion
import P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion
import P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion

/-!
Twelve supplied physical edges cannot end in the four-column prefix18,0,9,9.
The five-edge classifier is applied to the final five edges of the SAME history.
Each earlier alternative is eliminated by its already established local
obstruction. No existence of a history or actual196 occurrence is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases
open P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion
open P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion
open P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- A complete twelve-edge finite history with initial admissible width at least4
cannot end with columns18,0,9,9. The history may grow on arbitrary edges. -/
theorem eighteen_zero_nine_nine_has_no_twelve_predecessors
    (q : Nat → Nat → Nat) (L : Nat → Nat)
    (ha0 : Admissible (L 0) (q 0)) (hL0 : 4 ≤ L 0)
    (hw : ∀ t, t < 12 → nextWidth (q t) (L t) = L (t+1))
    (hn : ∀ t, t < 12 → ∀ i, i < L (t+1) →
      nextColumns (q t) (L t) i = q (t+1) i)
    (hp0 : q 12 0 = 18) (hp1 : q 12 1 = 0)
    (hp2 : q 12 2 = 9) (hp3 : q 12 3 = 9) : False := by
  have hs : ∀ t, t ≤ 12 → Admissible (L t) (q t) ∧ 4 ≤ L t := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨ha0, hL0⟩
    | succ t ih =>
        intro ht
        obtain ⟨ha, hL⟩ := ih (by omega)
        have ht12 : t < 12 := by omega
        have he := hw t ht12
        have haNext := NormalizationBridge.admissible_next (q t) (L t) ha
        rw [he] at haNext
        have hb := NormalizationBridge.admissible_congr (L (t+1))
          (nextColumns (q t) (L t)) (q (t+1)) haNext (hn t ht12)
        have hmono : L t ≤ L (t+1) := by
          rw [← he]
          unfold nextWidth
          split <;> omega
        exact ⟨hb, Nat.le_trans hL hmono⟩
  have hc := five_predecessors_of_eighteen_zero_nine_nine_cases
    (q 7) (q 8) (q 9) (q 10) (q 11) (q 12)
    (L 7) (L 8) (L 9) (L 10) (L 11) (L 12)
    (hs 7 (by decide)).1 (hs 7 (by decide)).2
    (hw 7 (by decide)) (hw 8 (by decide)) (hw 9 (by decide))
    (hw 10 (by decide)) (hw 11 (by decide))
    (hn 7 (by decide)) (hn 8 (by decide)) (hn 9 (by decide))
    (hn 10 (by decide)) (hn 11 (by decide))
    hp0 hp1 hp2 hp3
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hc⟩
  rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have hL6 : 3 ≤ L 6 := by have h := (hs 6 (by decide)).2; omega
    have hL7 : 3 ≤ L 7 := by have h := (hs 7 (by decide)).2; omega
    exact (ten_one_eighteen_not_next_columns (q 6) (L 6)
      (hs 6 (by decide)).1 hL6
      ((hn 6 (by decide) 0 (by change 0 < L 7; omega)).trans h0)
      ((hn 6 (by decide) 1 (by change 1 < L 7; omega)).trans h1))
      ((hn 6 (by decide) 2 (by change 2 < L 7; omega)).trans h2)
  · exact ten_one_nine_zero_has_no_seven_predecessors q L ha0 hL0
      (fun t ht => hw t (by omega))
      (fun t ht => hn t (by omega)) h0 h1 h2 h3
  · exact ten_ten_eighteen_zero_or_nine_has_no_four_predecessors
      (q 3) (q 4) (q 5) (q 6) (q 7)
      (L 3) (L 4) (L 5) (L 6) (L 7)
      (hs 3 (by decide)).1 (hs 3 (by decide)).2
      ⟨(hw 3 (by decide)).symm, hn 3 (by decide)⟩
      ⟨(hw 4 (by decide)).symm, hn 4 (by decide)⟩
      ⟨(hw 5 (by decide)).symm, hn 5 (by decide)⟩
      ⟨(hw 6 (by decide)).symm, hn 6 (by decide)⟩ h0 h1 h2 h3

#print axioms eighteen_zero_nine_nine_has_no_twelve_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion
