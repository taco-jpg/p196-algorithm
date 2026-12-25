import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
The exact width19 folded word with the selected prefix and central16.
Every closed certificate below checks one actual Foundation transition.
The generic transfer uses equality only inside the actual finite width;
nothing is assumed about irrelevant values of the initial function outside19.
Source-only until its strict compile, same-object replay and imported audit pass.
-/

private def asColumns (xs : List Nat) : Nat → Nat :=
  fun i => xs.getD i 0

private def row0 : List Nat := [7, 4, 9, 9, 9, 1, 9, 9, 9, 16, 9, 9, 9, 1, 9, 9, 9, 4, 7]
private def row1 : List Nat := [14, 8, 18, 18, 18, 3, 9, 9, 9, 12, 9, 9, 9, 3, 18, 18, 18, 8, 14]
private def row2 : List Nat := [5, 13, 17, 18, 18, 12, 13, 9, 9, 2, 2, 9, 9, 13, 12, 18, 18, 17, 13, 5]
private def row3 : List Nat := [11, 7, 16, 18, 18, 6, 7, 9, 9, 5, 5, 9, 9, 7, 6, 18, 18, 16, 7, 11]
private def row4 : List Nat := [2, 9, 14, 16, 18, 15, 13, 16, 18, 14, 10, 14, 18, 16, 13, 15, 18, 16, 14, 9, 2]
private def row5 : List Nat := [5, 9, 9, 14, 18, 12, 8, 14, 18, 10, 2, 10, 18, 14, 8, 12, 18, 14, 9, 9, 5]
private def row6 : List Nat := [11, 9, 9, 9, 18, 5, 18, 9, 18, 1, 6, 1, 18, 9, 18, 5, 18, 9, 9, 9, 11]
private def row7 : List Nat := [2, 2, 0, 0, 9, 14, 14, 9, 9, 10, 7, 7, 10, 9, 9, 14, 14, 9, 0, 0, 2, 2]
private def row8 : List Nat := [4, 4, 0, 1, 9, 9, 10, 0, 0, 1, 15, 15, 1, 0, 0, 10, 9, 9, 1, 0, 4, 4]
private def row9 : List Nat := [8, 8, 0, 3, 9, 9, 0, 1, 0, 3, 11, 11, 3, 0, 1, 0, 9, 9, 3, 0, 8, 8]

private theorem next_state_congr
    (q r : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i = r i) :
    nextWidth q L = nextWidth r L ∧
      (∀ i, i < nextWidth r L →
        nextColumns q L i = nextColumns r L i) := by
  have hc := carry_congr_upto q r L h L (Nat.le_refl L)
  refine ⟨?_, ?_⟩
  · unfold nextWidth
    rw [hc]
  · intro i hi
    by_cases hz : carry r L = 0
    · have hiL : i < L := by simpa only [nextWidth, hz, if_true] using hi
      have hjL : L - 1 - i < L := by omega
      simp only [nextColumns, hc, hz, if_true, columnSum, reflected]
      rw [output_congr_upto q r L h i hiL,
        output_congr_upto q r L h (L - 1 - i) hjL]
    · simp only [nextColumns, hc, hz, if_false, columnSum, reflected]
      rw [extended_congr_upto q r L h i,
        extended_congr_upto q r L h (L + 1 - 1 - i)]

private theorem initial_agreement
    (s : Nat → Nat) (ha : Admissible 19 s)
    (hprefix : ∀ i : Fin 10,
      s i.val = ([7, 4, 9, 9, 9, 1, 9, 9, 9, 16] : List Nat).getD i.val 0) :
    ∀ i, i < 19 → s i = asColumns row0 i := by
  have hleft : ∀ i : Fin 10,
      ([7, 4, 9, 9, 9, 1, 9, 9, 9, 16] : List Nat).getD i.val 0 =
        asColumns row0 i.val := by decide
  have hsym : ∀ i : Fin 19,
      asColumns row0 i.val = asColumns row0 (18 - i.val) := by decide
  have hfirst (i : Nat) (hi : i < 10) : s i = asColumns row0 i :=
    (hprefix ⟨i, hi⟩).trans (hleft ⟨i, hi⟩)
  intro i hi
  by_cases hl : i < 10
  · exact hfirst i hl
  · have hm : 18 - i < 10 := by omega
    have hp := ha.2.2.2.1 i hi
    change s i = s (18 - i) at hp
    exact hp.trans ((hfirst (18 - i) hm).trans (hsym ⟨i, hi⟩).symm)

private theorem advance
    (s : Nat → Nat) (L k : Nat) (xs ys : List Nat)
    (hstate : (iterPairs s L k).1 = xs.length ∧
      (∀ i, i < xs.length → (iterPairs s L k).2 i = asColumns xs i))
    (hstep : nextWidth (asColumns xs) xs.length = ys.length ∧
      (∀ i : Fin ys.length,
        nextColumns (asColumns xs) xs.length i.val = asColumns ys i.val)) :
    (iterPairs s L (k + 1)).1 = ys.length ∧
      (∀ i, i < ys.length → (iterPairs s L (k + 1)).2 i = asColumns ys i) := by
  have hc := next_state_congr (iterPairs s L k).2
    (asColumns xs) xs.length hstate.2
  refine ⟨?_, ?_⟩
  · change nextWidth (iterPairs s L k).2 (iterPairs s L k).1 = ys.length
    rw [hstate.1]
    exact hc.1.trans hstep.1
  · intro i hi
    change nextColumns (iterPairs s L k).2 (iterPairs s L k).1 i =
      asColumns ys i
    rw [hstate.1]
    have hfit : i < nextWidth (asColumns xs) xs.length := by
      rw [hstep.1]
      exact hi
    exact (hc.2 i hfit).trans (hstep.2 ⟨i, hi⟩)

private theorem step0 :
    nextWidth (asColumns row0) row0.length = row1.length ∧
      (∀ i : Fin row1.length,
        nextColumns (asColumns row0) row0.length i.val =
          asColumns row1 i.val) := by
  decide

private theorem step1 :
    nextWidth (asColumns row1) row1.length = row2.length ∧
      (∀ i : Fin row2.length,
        nextColumns (asColumns row1) row1.length i.val =
          asColumns row2 i.val) := by
  decide

private theorem step2 :
    nextWidth (asColumns row2) row2.length = row3.length ∧
      (∀ i : Fin row3.length,
        nextColumns (asColumns row2) row2.length i.val =
          asColumns row3 i.val) := by
  decide

private theorem step3 :
    nextWidth (asColumns row3) row3.length = row4.length ∧
      (∀ i : Fin row4.length,
        nextColumns (asColumns row3) row3.length i.val =
          asColumns row4 i.val) := by
  decide

private theorem step4 :
    nextWidth (asColumns row4) row4.length = row5.length ∧
      (∀ i : Fin row5.length,
        nextColumns (asColumns row4) row4.length i.val =
          asColumns row5 i.val) := by
  decide

private theorem step5 :
    nextWidth (asColumns row5) row5.length = row6.length ∧
      (∀ i : Fin row6.length,
        nextColumns (asColumns row5) row5.length i.val =
          asColumns row6 i.val) := by
  decide

private theorem step6 :
    nextWidth (asColumns row6) row6.length = row7.length ∧
      (∀ i : Fin row7.length,
        nextColumns (asColumns row6) row6.length i.val =
          asColumns row7 i.val) := by
  decide

private theorem step7 :
    nextWidth (asColumns row7) row7.length = row8.length ∧
      (∀ i : Fin row8.length,
        nextColumns (asColumns row7) row7.length i.val =
          asColumns row8 i.val) := by
  decide

private theorem step8 :
    nextWidth (asColumns row8) row8.length = row9.length ∧
      (∀ i : Fin row9.length,
        nextColumns (asColumns row8) row8.length i.val =
          asColumns row9 i.val) := by
  decide

/-- Exact actual terminal obstruction at width19, with no clock assumption. -/
theorem sixteen_tail_width_nineteen_terminal_high
    (s : Nat → Nat) (ha : Admissible 19 s)
    (hprefix : ∀ i : Fin 10,
      s i.val = ([7, 4, 9, 9, 9, 1, 9, 9, 9, 16] : List Nat).getD i.val 0) :
    (iterPairs s 19 9).1 = 22 ∧ (iterPairs s 19 9).2 10 = 11 := by
  have h0 : (iterPairs s 19 0).1 = row0.length ∧
      (∀ i, i < row0.length →
        (iterPairs s 19 0).2 i = asColumns row0 i) :=
    ⟨rfl, initial_agreement s ha hprefix⟩
  have h1 := advance s 19 0 row0 row1 h0 step0
  have h2 := advance s 19 1 row1 row2 h1 step1
  have h3 := advance s 19 2 row2 row3 h2 step2
  have h4 := advance s 19 3 row3 row4 h3 step3
  have h5 := advance s 19 4 row4 row5 h4 step4
  have h6 := advance s 19 5 row5 row6 h5 step5
  have h7 := advance s 19 6 row6 row7 h6 step6
  have h8 := advance s 19 7 row7 row8 h7 step7
  have h9 := advance s 19 8 row8 row9 h8 step8
  exact ⟨h9.1, h9.2 10 (by decide)⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion.sixteen_tail_width_nineteen_terminal_high

/-- Any terminal-low actual history with this initial prefix has width other than19. -/
theorem sixteen_tail_terminal_low_width_ne_nineteen
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s)
    (hprefix : ∀ i : Fin 10,
      s i.val = ([7, 4, 9, 9, 9, 1, 9, 9, 9, 16] : List Nat).getD i.val 0)
    (hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9) :
    L ≠ 19 := by
  intro heq
  subst L
  obtain ⟨hw, hv⟩ := sixteen_tail_width_nineteen_terminal_high s ha hprefix
  have hi : 10 < (iterPairs s 19 9).1 := by rw [hw]; decide
  have h := hterminal 10 hi
  rw [hv] at h
  omega

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion.sixteen_tail_terminal_low_width_ne_nineteen

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixteenWidthNineteenExclusion
