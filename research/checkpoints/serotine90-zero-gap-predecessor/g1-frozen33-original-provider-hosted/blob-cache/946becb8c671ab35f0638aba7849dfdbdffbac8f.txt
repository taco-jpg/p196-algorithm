import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Exact physical inverse for a next-column prefix [1,6,4].
Only the supplied admissible row and width at least3 are assumed.
The accepted one-six delay theorem is reused; no prefix table, numerical
orbit, age, center, inverse enumeration or native computation is used.
-/
namespace P196.Direct196Nongrowth.Earlier000OneSixFourIncoming

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem bit_one (b : Nat) (hb : b ≤ 1) (hn : b ≠ 0) :
    b = 1 := by omega

private theorem reflected_index (L i : Nat) :
    L - 1 - i = L - (i+1) := by omega

private theorem delay_four (r d : Nat) (hd : 4 ≤ d)
    (he : 4 = r+d) : d = 4 ∧ r = 0 := by omega

private theorem second_selected (x b : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1)
    (hCases : x = 5 ∨ x = 14)
    (he : 4 = (x+b)%10) : x = 14 ∧ b = 0 := by
  rcases hCases with h | h <;> omega

private theorem third_selected (x : Nat) (hx : x ≤ 18)
    (he : (x+1)%10 = 0) : x = 9 := by omega

private theorem back_three_zero (b : Nat) (hb : b ≤ 1)
    (he : 0 = (9+b)/10) : b = 0 := by omega

theorem one_six_four_predecessor
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 4) :
    carry q L = 1 ∧ nextWidth q L = L+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (L-1) = 1 ∧ carry q (L-2) = 0 ∧ carry q (L-3) = 0 := by
  have hGrow : carry q L = 1 := by
    have hBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    by_cases hZero : carry q L = 0
    · have hOuter := no_overflow_outer_ge_two q L ha hZero
      have hBad : 2 ≤ 1 := by simpa only [h0] using hOuter
      exact False.elim ((by decide : ¬ 2 ≤ 1) hBad)
    · exact bit_one (carry q L) hBit hZero
  have hWidth : nextWidth q L = L+1 := by
    simp only [nextWidth, hGrow, Nat.one_ne_zero, if_false]
  have hOld := overflow_one_six_forces_large_delay q L ha hL hGrow h0 h1
  have hQ0 : q 0 = 10 := hOld.1
  have hTwo : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 3) hL
  have hOne : 1 < L := Nat.lt_trans (by decide : 1 < 2) hTwo
  have hEmission := folded_emission_overflow q L 2 hTwo hGrow
  have hEmission4 : 4 = (q 2 + carry q 2)%10 + extended q L (L-2) := by
    simpa only [h2] using hEmission
  have hDelay := delay_four ((q 2 + carry q 2)%10)
    (extended q L (L-2)) hOld.2.2 hEmission4
  have hFoldedDelay := folded_delay_update q L 1 hOne ha.2.2.2.1
  have hDelay1 : 4 = (q 1 + carry q (L-2))%10 := by
    simpa only [reflected_index, Nat.reduceAdd, hDelay.1] using hFoldedDelay
  obtain ⟨hQ1, hBack2⟩ := second_selected (q 1) (carry q (L-2))
    (ha.2.2.1 1 hOne)
    (carry_bounded q L ha.2.2.1 (L-2) (Nat.sub_le _ _))
    hOld.2.1 hDelay1
  have hLow1 : carry q 1 = 1 := by
    calc
      carry q 1 = (q 0 + 0)/10 := rfl
      _ = (10+0)/10 := congrArg (fun x => (x+0)/10) hQ0
      _ = 1 := rfl
  have hLow2 : carry q 2 = 1 := by
    calc
      carry q 2 = (q 1 + carry q 1)/10 := rfl
      _ = (14+1)/10 := by rw [hQ1, hLow1]
      _ = 1 := rfl
  have hQ2 := third_selected (q 2) (ha.2.2.1 2 hTwo)
    (by simpa only [hLow2] using hDelay.2)
  have hLow3 : carry q 3 = 1 := by
    calc
      carry q 3 = (q 2 + carry q 2)/10 := rfl
      _ = (9+1)/10 := by rw [hQ2, hLow2]
      _ = 1 := rfl
  have hRef1 : carry q (L-1) = (q 1 + carry q (L-2))/10 := by
    simpa only [reflected_index, Nat.reduceAdd] using
      (folded_carry_transition q L 1 hOne ha.2.2.2.1).2
  have hBack1 : carry q (L-1) = 1 := by
    calc
      carry q (L-1) = (q 1 + carry q (L-2))/10 := hRef1
      _ = (14+0)/10 := by rw [hQ1, hBack2]
      _ = 1 := rfl
  have hRef2 : 0 = (9 + carry q (L-3))/10 := by
    simpa only [reflected_index, Nat.reduceAdd, hBack2, hQ2] using
      (folded_carry_transition q L 2 hTwo ha.2.2.2.1).2
  have hBack3 := back_three_zero (carry q (L-3))
    (carry_bounded q L ha.2.2.1 (L-3) (Nat.sub_le _ _)) hRef2
  exact ⟨hGrow, hWidth, hQ0, hQ1, hQ2, hLow1, hLow2, hLow3,
    hBack1, hBack2, hBack3⟩

#print axioms one_six_four_predecessor

end P196.Direct196Nongrowth.Earlier000OneSixFourIncoming
