import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! A canonical residue-zero numeral with seven SAME predecessors and the
retained nine-step terminal-low window. The first numerical palindrome is at17.
This is not an original196 orbit attachment. Native verification is pending. -/

private def asColumns (xs : List Nat) : Nat → Nat :=
  fun i => xs.getD i 0

private def row0 : List Nat := [3, 0, 4, 15, 1, 17, 1, 13, 16, 10, 1, 3, 7, 6, 6, 7, 3, 1, 10, 16, 13, 1, 17, 1, 15, 4, 0, 3]
private def row1 : List Nat := [6, 0, 9, 10, 4, 14, 4, 7, 14, 1, 3, 6, 14, 12, 12, 14, 6, 3, 1, 14, 7, 4, 14, 4, 10, 9, 0, 6]
private def row2 : List Nat := [12, 1, 9, 0, 10, 8, 9, 15, 8, 3, 6, 13, 9, 6, 6, 9, 13, 6, 3, 8, 15, 9, 8, 10, 0, 9, 1, 12]
private def row3 : List Nat := [3, 4, 10, 9, 1, 9, 18, 5, 14, 11, 9, 10, 3, 16, 12, 16, 3, 10, 9, 11, 14, 5, 18, 9, 1, 9, 10, 4, 3]
private def row4 : List Nat := [6, 9, 0, 9, 4, 9, 16, 12, 9, 4, 0, 1, 8, 13, 6, 13, 8, 1, 0, 4, 9, 12, 16, 9, 4, 9, 0, 9, 6]
private def row5 : List Nat := [12, 18, 0, 18, 9, 9, 13, 5, 9, 9, 0, 2, 17, 6, 14, 6, 17, 2, 0, 9, 9, 5, 13, 9, 9, 18, 0, 18, 12]
private def row6 : List Nat := [3, 12, 9, 9, 9, 0, 4, 9, 14, 18, 9, 2, 10, 14, 11, 11, 14, 10, 2, 9, 18, 14, 9, 4, 0, 9, 9, 9, 12, 3]
private def row7 : List Nat := [7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9, 6, 1, 10, 4, 4, 10, 1, 6, 9, 17, 9, 9, 9, 1, 9, 9, 9, 4, 7]
private def row8 : List Nat := [14, 8, 18, 18, 18, 3, 9, 9, 9, 14, 9, 13, 3, 0, 9, 9, 0, 3, 13, 9, 14, 9, 9, 9, 3, 18, 18, 18, 8, 14]
private def row9 : List Nat := [5, 13, 17, 18, 18, 12, 13, 9, 9, 4, 5, 4, 7, 3, 9, 18, 9, 3, 7, 4, 5, 4, 9, 9, 13, 12, 18, 18, 17, 13, 5]
private def row10 : List Nat := [11, 7, 16, 18, 18, 6, 7, 9, 9, 9, 10, 8, 14, 7, 9, 16, 9, 7, 14, 8, 10, 9, 9, 9, 7, 6, 18, 18, 16, 7, 11]
private def row11 : List Nat := [2, 9, 14, 16, 18, 15, 13, 17, 9, 9, 0, 9, 13, 12, 17, 6, 6, 17, 12, 13, 9, 0, 9, 9, 17, 13, 15, 18, 16, 14, 9, 2]
private def row12 : List Nat := [5, 9, 9, 14, 18, 12, 8, 15, 9, 9, 2, 9, 7, 6, 15, 13, 13, 15, 6, 7, 9, 2, 9, 9, 15, 8, 12, 18, 14, 9, 9, 5]
private def row13 : List Nat := [11, 9, 9, 9, 18, 5, 18, 10, 9, 9, 5, 18, 14, 13, 11, 8, 8, 11, 13, 14, 18, 5, 9, 9, 10, 18, 5, 18, 9, 9, 9, 11]
private def row14 : List Nat := [2, 2, 0, 0, 9, 14, 14, 10, 0, 9, 15, 14, 14, 9, 6, 10, 16, 10, 6, 9, 14, 14, 15, 9, 0, 10, 14, 14, 9, 0, 0, 2, 2]
private def row15 : List Nat := [4, 4, 0, 1, 9, 9, 10, 1, 2, 9, 11, 10, 9, 9, 14, 1, 14, 1, 14, 9, 9, 10, 11, 9, 2, 1, 10, 9, 9, 1, 0, 4, 4]
private def row16 : List Nat := [8, 8, 0, 3, 9, 9, 0, 3, 5, 9, 3, 2, 0, 0, 9, 4, 8, 4, 9, 0, 0, 2, 3, 9, 5, 3, 0, 9, 9, 3, 0, 8, 8]

def initialColumns : Nat → Nat := asColumns row0

def initialDigits : Nat → Nat :=
  asColumns [0, 0, 0, 6, 0, 8, 0, 4, 7, 1, 0, 0, 2, 0, 6, 5, 3, 1, 9, 9, 9, 1, 9, 1, 9, 4, 0, 3]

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

private theorem carry_of_state
    (s : Nat → Nat) (L k : Nat) (xs : List Nat)
    (hstate : (iterPairs s L k).1 = xs.length ∧
      (∀ i, i < xs.length → (iterPairs s L k).2 i = asColumns xs i)) :
    carry (iterPairs s L k).2 (iterPairs s L k).1 =
      carry (asColumns xs) xs.length := by
  rw [hstate.1]
  exact carry_congr_upto (iterPairs s L k).2 (asColumns xs)
    xs.length hstate.2 xs.length (Nat.le_refl xs.length)

private theorem initial_admissible : Admissible 28 initialColumns := by
  have hf : ∀ i : Fin 28,
      initialColumns i.val ≤ 18 ∧
      initialColumns i.val = initialColumns (27 - i.val) ∧
      (i.val = 27 - i.val → initialColumns i.val % 2 = 0) := by decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact (hf ⟨i, hi⟩).1
  · intro i hi
    exact (hf ⟨i, hi⟩).2.1
  · intro i hi he
    exact (hf ⟨i, hi⟩).2.2 he

theorem residue_zero_ancestor_numeral_realizes_columns :
    Canonical 3049191999135602001740806000 initialDigits 28 ∧
      (∀ i : Fin 28, columnSum initialDigits 28 i.val = initialColumns i.val) ∧
      3049191999135602001740806000 % 11 = 0 ∧ 3049191999135602001740806000 % 9 = 7 := by
  have hb : ∀ i : Fin 28, initialDigits i.val ≤ 9 := by decide
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, ?_, by decide, by decide⟩
  · intro i hi
    exact hb ⟨i, hi⟩
  · decide

#print axioms P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.residue_zero_ancestor_numeral_realizes_columns

private theorem step0 :
    nextWidth (asColumns row0) row0.length = row1.length ∧
      (∀ i : Fin row1.length,
        nextColumns (asColumns row0) row0.length i.val =
          asColumns row1 i.val) := by decide

private theorem step1 :
    nextWidth (asColumns row1) row1.length = row2.length ∧
      (∀ i : Fin row2.length,
        nextColumns (asColumns row1) row1.length i.val =
          asColumns row2 i.val) := by decide

private theorem step2 :
    nextWidth (asColumns row2) row2.length = row3.length ∧
      (∀ i : Fin row3.length,
        nextColumns (asColumns row2) row2.length i.val =
          asColumns row3 i.val) := by decide

private theorem step3 :
    nextWidth (asColumns row3) row3.length = row4.length ∧
      (∀ i : Fin row4.length,
        nextColumns (asColumns row3) row3.length i.val =
          asColumns row4 i.val) := by decide

private theorem step4 :
    nextWidth (asColumns row4) row4.length = row5.length ∧
      (∀ i : Fin row5.length,
        nextColumns (asColumns row4) row4.length i.val =
          asColumns row5 i.val) := by decide

private theorem step5 :
    nextWidth (asColumns row5) row5.length = row6.length ∧
      (∀ i : Fin row6.length,
        nextColumns (asColumns row5) row5.length i.val =
          asColumns row6 i.val) := by decide

private theorem step6 :
    nextWidth (asColumns row6) row6.length = row7.length ∧
      (∀ i : Fin row7.length,
        nextColumns (asColumns row6) row6.length i.val =
          asColumns row7 i.val) := by decide

private theorem step7 :
    nextWidth (asColumns row7) row7.length = row8.length ∧
      (∀ i : Fin row8.length,
        nextColumns (asColumns row7) row7.length i.val =
          asColumns row8 i.val) := by decide

private theorem step8 :
    nextWidth (asColumns row8) row8.length = row9.length ∧
      (∀ i : Fin row9.length,
        nextColumns (asColumns row8) row8.length i.val =
          asColumns row9 i.val) := by decide

private theorem step9 :
    nextWidth (asColumns row9) row9.length = row10.length ∧
      (∀ i : Fin row10.length,
        nextColumns (asColumns row9) row9.length i.val =
          asColumns row10 i.val) := by decide

private theorem step10 :
    nextWidth (asColumns row10) row10.length = row11.length ∧
      (∀ i : Fin row11.length,
        nextColumns (asColumns row10) row10.length i.val =
          asColumns row11 i.val) := by decide

private theorem step11 :
    nextWidth (asColumns row11) row11.length = row12.length ∧
      (∀ i : Fin row12.length,
        nextColumns (asColumns row11) row11.length i.val =
          asColumns row12 i.val) := by decide

private theorem step12 :
    nextWidth (asColumns row12) row12.length = row13.length ∧
      (∀ i : Fin row13.length,
        nextColumns (asColumns row12) row12.length i.val =
          asColumns row13 i.val) := by decide

private theorem step13 :
    nextWidth (asColumns row13) row13.length = row14.length ∧
      (∀ i : Fin row14.length,
        nextColumns (asColumns row13) row13.length i.val =
          asColumns row14 i.val) := by decide

private theorem step14 :
    nextWidth (asColumns row14) row14.length = row15.length ∧
      (∀ i : Fin row15.length,
        nextColumns (asColumns row14) row14.length i.val =
          asColumns row15 i.val) := by decide

private theorem step15 :
    nextWidth (asColumns row15) row15.length = row16.length ∧
      (∀ i : Fin row16.length,
        nextColumns (asColumns row15) row15.length i.val =
          asColumns row16 i.val) := by decide

theorem seven_predecessor_nine_step_window :
    Admissible 28 initialColumns ∧
    (∀ k : Fin 7,
      carry (iterPairs initialColumns 28 k.val).2 (iterPairs initialColumns 28 k.val).1 =
        ([0, 0, 1, 0, 0, 1, 0] : List Nat).getD k.val 0) ∧
    (iterPairs initialColumns 28 7).1 = 30 ∧
    (∀ i : Fin 11,
      (iterPairs initialColumns 28 7).2 i.val = ([7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9] : List Nat).getD i.val 0) ∧
    carry (iterPairs initialColumns 28 7).2 ((iterPairs initialColumns 28 7).1 - 6) = 1 ∧
    (∀ k : Fin 9,
      carry (iterPairs initialColumns 28 (7 + k.val)).2
        (iterPairs initialColumns 28 (7 + k.val)).1 =
          ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0) ∧
    (∀ k : Fin 7,
      (iterPairs initialColumns 28 (7 + k.val)).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs initialColumns 28 (7 + k.val)).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0) ∧
    (iterPairs initialColumns 28 16).1 = 33 ∧
    (∀ i, i < (iterPairs initialColumns 28 16).1 →
      (iterPairs initialColumns 28 16).2 i ≤ 9) := by
  have h0 : (iterPairs initialColumns 28 0).1 = row0.length ∧
      (∀ i, i < row0.length →
        (iterPairs initialColumns 28 0).2 i = asColumns row0 i) :=
    ⟨rfl, fun _ _ => rfl⟩
  have h1 := advance initialColumns 28 0 row0 row1 h0 step0
  have h2 := advance initialColumns 28 1 row1 row2 h1 step1
  have h3 := advance initialColumns 28 2 row2 row3 h2 step2
  have h4 := advance initialColumns 28 3 row3 row4 h3 step3
  have h5 := advance initialColumns 28 4 row4 row5 h4 step4
  have h6 := advance initialColumns 28 5 row5 row6 h5 step5
  have h7 := advance initialColumns 28 6 row6 row7 h6 step6
  have h8 := advance initialColumns 28 7 row7 row8 h7 step7
  have h9 := advance initialColumns 28 8 row8 row9 h8 step8
  have h10 := advance initialColumns 28 9 row9 row10 h9 step9
  have h11 := advance initialColumns 28 10 row10 row11 h10 step10
  have h12 := advance initialColumns 28 11 row11 row12 h11 step11
  have h13 := advance initialColumns 28 12 row12 row13 h12 step12
  have h14 := advance initialColumns 28 13 row13 row14 h13 step13
  have h15 := advance initialColumns 28 14 row14 row15 h14 step14
  have h16 := advance initialColumns 28 15 row15 row16 h15 step15
  have hc0 : carry (iterPairs initialColumns 28 0).2
      (iterPairs initialColumns 28 0).1 = 0 :=
    (carry_of_state initialColumns 28 0 row0 h0).trans (by decide)
  have hc1 : carry (iterPairs initialColumns 28 1).2
      (iterPairs initialColumns 28 1).1 = 0 :=
    (carry_of_state initialColumns 28 1 row1 h1).trans (by decide)
  have hc2 : carry (iterPairs initialColumns 28 2).2
      (iterPairs initialColumns 28 2).1 = 1 :=
    (carry_of_state initialColumns 28 2 row2 h2).trans (by decide)
  have hc3 : carry (iterPairs initialColumns 28 3).2
      (iterPairs initialColumns 28 3).1 = 0 :=
    (carry_of_state initialColumns 28 3 row3 h3).trans (by decide)
  have hc4 : carry (iterPairs initialColumns 28 4).2
      (iterPairs initialColumns 28 4).1 = 0 :=
    (carry_of_state initialColumns 28 4 row4 h4).trans (by decide)
  have hc5 : carry (iterPairs initialColumns 28 5).2
      (iterPairs initialColumns 28 5).1 = 1 :=
    (carry_of_state initialColumns 28 5 row5 h5).trans (by decide)
  have hc6 : carry (iterPairs initialColumns 28 6).2
      (iterPairs initialColumns 28 6).1 = 0 :=
    (carry_of_state initialColumns 28 6 row6 h6).trans (by decide)
  have hc7 : carry (iterPairs initialColumns 28 7).2
      (iterPairs initialColumns 28 7).1 = 0 :=
    (carry_of_state initialColumns 28 7 row7 h7).trans (by decide)
  have hc8 : carry (iterPairs initialColumns 28 8).2
      (iterPairs initialColumns 28 8).1 = 1 :=
    (carry_of_state initialColumns 28 8 row8 h8).trans (by decide)
  have hc9 : carry (iterPairs initialColumns 28 9).2
      (iterPairs initialColumns 28 9).1 = 0 :=
    (carry_of_state initialColumns 28 9 row9 h9).trans (by decide)
  have hc10 : carry (iterPairs initialColumns 28 10).2
      (iterPairs initialColumns 28 10).1 = 1 :=
    (carry_of_state initialColumns 28 10 row10 h10).trans (by decide)
  have hc11 : carry (iterPairs initialColumns 28 11).2
      (iterPairs initialColumns 28 11).1 = 0 :=
    (carry_of_state initialColumns 28 11 row11 h11).trans (by decide)
  have hc12 : carry (iterPairs initialColumns 28 12).2
      (iterPairs initialColumns 28 12).1 = 0 :=
    (carry_of_state initialColumns 28 12 row12 h12).trans (by decide)
  have hc13 : carry (iterPairs initialColumns 28 13).2
      (iterPairs initialColumns 28 13).1 = 1 :=
    (carry_of_state initialColumns 28 13 row13 h13).trans (by decide)
  have hc14 : carry (iterPairs initialColumns 28 14).2
      (iterPairs initialColumns 28 14).1 = 0 :=
    (carry_of_state initialColumns 28 14 row14 h14).trans (by decide)
  have hc15 : carry (iterPairs initialColumns 28 15).2
      (iterPairs initialColumns 28 15).1 = 0 :=
    (carry_of_state initialColumns 28 15 row15 h15).trans (by decide)
  have hd7 : (iterPairs initialColumns 28 7).2 0 = 7 ∧
      (iterPairs initialColumns 28 7).2 1 = 4 :=
    ⟨(h7.2 0 (by decide)).trans (by decide),
      (h7.2 1 (by decide)).trans (by decide)⟩
  have hd8 : (iterPairs initialColumns 28 8).2 0 = 14 ∧
      (iterPairs initialColumns 28 8).2 1 = 8 :=
    ⟨(h8.2 0 (by decide)).trans (by decide),
      (h8.2 1 (by decide)).trans (by decide)⟩
  have hd9 : (iterPairs initialColumns 28 9).2 0 = 5 ∧
      (iterPairs initialColumns 28 9).2 1 = 13 :=
    ⟨(h9.2 0 (by decide)).trans (by decide),
      (h9.2 1 (by decide)).trans (by decide)⟩
  have hd10 : (iterPairs initialColumns 28 10).2 0 = 11 ∧
      (iterPairs initialColumns 28 10).2 1 = 7 :=
    ⟨(h10.2 0 (by decide)).trans (by decide),
      (h10.2 1 (by decide)).trans (by decide)⟩
  have hd11 : (iterPairs initialColumns 28 11).2 0 = 2 ∧
      (iterPairs initialColumns 28 11).2 1 = 9 :=
    ⟨(h11.2 0 (by decide)).trans (by decide),
      (h11.2 1 (by decide)).trans (by decide)⟩
  have hd12 : (iterPairs initialColumns 28 12).2 0 = 5 ∧
      (iterPairs initialColumns 28 12).2 1 = 9 :=
    ⟨(h12.2 0 (by decide)).trans (by decide),
      (h12.2 1 (by decide)).trans (by decide)⟩
  have hd13 : (iterPairs initialColumns 28 13).2 0 = 11 ∧
      (iterPairs initialColumns 28 13).2 1 = 9 :=
    ⟨(h13.2 0 (by decide)).trans (by decide),
      (h13.2 1 (by decide)).trans (by decide)⟩
  refine ⟨initial_admissible, ?_, h7.1, ?_, ?_, ?_, ?_, h16.1, ?_⟩
  · intro k
    have hkbound := k.isLt
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by omega
    rcases hcases with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6
    · rw [hk0]
      exact hc0
    · rw [hk1]
      exact hc1
    · rw [hk2]
      exact hc2
    · rw [hk3]
      exact hc3
    · rw [hk4]
      exact hc4
    · rw [hk5]
      exact hc5
    · rw [hk6]
      exact hc6
  · intro i
    have hp : ∀ j : Fin 11, asColumns row7 j.val =
        ([7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9] : List Nat).getD j.val 0 := by decide
    exact (h7.2 i.val (Nat.lt_of_lt_of_le i.isLt
      (by decide : 11 ≤ row7.length))).trans (hp i)
  · rw [h7.1]
    exact (carry_congr_upto (iterPairs initialColumns 28 7).2
      (asColumns row7) row7.length h7.2 (row7.length - 6)
      (Nat.sub_le row7.length 6)).trans (by decide)
  · intro k
    have hkbound := k.isLt
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 := by omega
    rcases hcases with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8
    · rw [hk0]
      exact hc7
    · rw [hk1]
      exact hc8
    · rw [hk2]
      exact hc9
    · rw [hk3]
      exact hc10
    · rw [hk4]
      exact hc11
    · rw [hk5]
      exact hc12
    · rw [hk6]
      exact hc13
    · rw [hk7]
      exact hc14
    · rw [hk8]
      exact hc15
  · intro k
    have hkbound := k.isLt
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by omega
    rcases hcases with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6
    · rw [hk0]
      exact hd7
    · rw [hk1]
      exact hd8
    · rw [hk2]
      exact hd9
    · rw [hk3]
      exact hd10
    · rw [hk4]
      exact hd11
    · rw [hk5]
      exact hd12
    · rw [hk6]
      exact hd13
  · intro i hi
    have hfit : i < row16.length := by rw [← h16.1]; exact hi
    rw [h16.2 i hfit]
    have hsmall : ∀ j : Fin 33, asColumns row16 j.val ≤ 9 := by decide
    exact hsmall ⟨i, hfit⟩

#print axioms P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessor_nine_step_window

private theorem numeric_step0 :
    Lychrel196.step 3049191999135602001740806000 = 3055272470137667321732725403 := by decide
private theorem numeric_step1 :
    Lychrel196.step 3055272470137667321732725403 = 6100544841375334632475450906 := by decide
private theorem numeric_step2 :
    Lychrel196.step 6100544841375334632475450906 = 12191090583739670363959900922 := by decide
private theorem numeric_step3 :
    Lychrel196.step 12191090583739670363959900922 = 35092086520047364102468920043 := by decide
private theorem numeric_step4 :
    Lychrel196.step 35092086520047364102468920043 = 69095072940193738105036949096 := by decide
private theorem numeric_step5 :
    Lychrel196.step 69095072940193738105036949096 = 138190035990377477209964008192 := by decide
private theorem numeric_step6 :
    Lychrel196.step 138190035990377477209964008192 = 429990505893152250309494100023 := by decide
private theorem numeric_step7 :
    Lychrel196.step 429990505893152250309494100023 = 749992000796204501707999199947 := by decide
private theorem numeric_step8 :
    Lychrel196.step 749992000796204501707999199947 = 1499984000503309904404999499894 := by decide
private theorem numeric_step9 :
    Lychrel196.step 1499984000503309904404999499894 = 6489933994547408937455004399835 := by decide
private theorem numeric_step10 :
    Lychrel196.step 6489933994547408937455004399835 = 11879868000094806984909997799681 := by decide
private theorem numeric_step11 :
    Lychrel196.step 11879868000094806984909997799681 = 30579647991043767833910084697492 := by decide
private theorem numeric_step12 :
    Lychrel196.step 30579647991043767833910084697492 = 60059295992977644567930059394995 := by decide
private theorem numeric_step13 :
    Lychrel196.step 60059295992977644567930059394995 = 120008690996954189245860018690001 := by decide
private theorem numeric_step14 :
    Lychrel196.step 120008690996954189245860018690001 = 220105501065497170705559115490022 := by decide
private theorem numeric_step15 :
    Lychrel196.step 220105501065497170705559115490022 = 440200013021004242500119220991044 := by decide
private theorem numeric_step16 :
    Lychrel196.step 440200013021004242500119220991044 = 880399035932009484900239530993088 := by decide

private theorem numeric_orbit0 : Lychrel196.orbit 3049191999135602001740806000 0 = 3049191999135602001740806000 := rfl

private theorem numeric_orbit1 :
    Lychrel196.orbit 3049191999135602001740806000 1 = 3055272470137667321732725403 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 0) = 3055272470137667321732725403
  rw [numeric_orbit0]
  exact numeric_step0

private theorem numeric_orbit2 :
    Lychrel196.orbit 3049191999135602001740806000 2 = 6100544841375334632475450906 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 1) = 6100544841375334632475450906
  rw [numeric_orbit1]
  exact numeric_step1

private theorem numeric_orbit3 :
    Lychrel196.orbit 3049191999135602001740806000 3 = 12191090583739670363959900922 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 2) = 12191090583739670363959900922
  rw [numeric_orbit2]
  exact numeric_step2

private theorem numeric_orbit4 :
    Lychrel196.orbit 3049191999135602001740806000 4 = 35092086520047364102468920043 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 3) = 35092086520047364102468920043
  rw [numeric_orbit3]
  exact numeric_step3

private theorem numeric_orbit5 :
    Lychrel196.orbit 3049191999135602001740806000 5 = 69095072940193738105036949096 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 4) = 69095072940193738105036949096
  rw [numeric_orbit4]
  exact numeric_step4

private theorem numeric_orbit6 :
    Lychrel196.orbit 3049191999135602001740806000 6 = 138190035990377477209964008192 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 5) = 138190035990377477209964008192
  rw [numeric_orbit5]
  exact numeric_step5

private theorem numeric_orbit7 :
    Lychrel196.orbit 3049191999135602001740806000 7 = 429990505893152250309494100023 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 6) = 429990505893152250309494100023
  rw [numeric_orbit6]
  exact numeric_step6

private theorem numeric_orbit8 :
    Lychrel196.orbit 3049191999135602001740806000 8 = 749992000796204501707999199947 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 7) = 749992000796204501707999199947
  rw [numeric_orbit7]
  exact numeric_step7

private theorem numeric_orbit9 :
    Lychrel196.orbit 3049191999135602001740806000 9 = 1499984000503309904404999499894 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 8) = 1499984000503309904404999499894
  rw [numeric_orbit8]
  exact numeric_step8

private theorem numeric_orbit10 :
    Lychrel196.orbit 3049191999135602001740806000 10 = 6489933994547408937455004399835 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 9) = 6489933994547408937455004399835
  rw [numeric_orbit9]
  exact numeric_step9

private theorem numeric_orbit11 :
    Lychrel196.orbit 3049191999135602001740806000 11 = 11879868000094806984909997799681 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 10) = 11879868000094806984909997799681
  rw [numeric_orbit10]
  exact numeric_step10

private theorem numeric_orbit12 :
    Lychrel196.orbit 3049191999135602001740806000 12 = 30579647991043767833910084697492 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 11) = 30579647991043767833910084697492
  rw [numeric_orbit11]
  exact numeric_step11

private theorem numeric_orbit13 :
    Lychrel196.orbit 3049191999135602001740806000 13 = 60059295992977644567930059394995 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 12) = 60059295992977644567930059394995
  rw [numeric_orbit12]
  exact numeric_step12

private theorem numeric_orbit14 :
    Lychrel196.orbit 3049191999135602001740806000 14 = 120008690996954189245860018690001 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 13) = 120008690996954189245860018690001
  rw [numeric_orbit13]
  exact numeric_step13

private theorem numeric_orbit15 :
    Lychrel196.orbit 3049191999135602001740806000 15 = 220105501065497170705559115490022 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 14) = 220105501065497170705559115490022
  rw [numeric_orbit14]
  exact numeric_step14

private theorem numeric_orbit16 :
    Lychrel196.orbit 3049191999135602001740806000 16 = 440200013021004242500119220991044 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 15) = 440200013021004242500119220991044
  rw [numeric_orbit15]
  exact numeric_step15

private theorem numeric_orbit17 :
    Lychrel196.orbit 3049191999135602001740806000 17 = 880399035932009484900239530993088 := by
  change Lychrel196.step (Lychrel196.orbit 3049191999135602001740806000 16) = 880399035932009484900239530993088
  rw [numeric_orbit16]
  exact numeric_step16

theorem numeric_first_palindrome_at_seventeen :
    Lychrel196.Palindrome (Lychrel196.orbit 3049191999135602001740806000 17) ∧
      (∀ k : Fin 17, ¬ Lychrel196.Palindrome (Lychrel196.orbit 3049191999135602001740806000 k.val)) := by
  refine ⟨?_, ?_⟩
  · rw [numeric_orbit17]
    decide
  · intro k
    have hkbound := k.isLt
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 ∨ k.val = 8 ∨ k.val = 9 ∨ k.val = 10 ∨ k.val = 11 ∨ k.val = 12 ∨ k.val = 13 ∨ k.val = 14 ∨ k.val = 15 ∨ k.val = 16 := by omega
    rcases hcases with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9 | hk10 | hk11 | hk12 | hk13 | hk14 | hk15 | hk16
    · rw [hk0, numeric_orbit0]
      decide
    · rw [hk1, numeric_orbit1]
      decide
    · rw [hk2, numeric_orbit2]
      decide
    · rw [hk3, numeric_orbit3]
      decide
    · rw [hk4, numeric_orbit4]
      decide
    · rw [hk5, numeric_orbit5]
      decide
    · rw [hk6, numeric_orbit6]
      decide
    · rw [hk7, numeric_orbit7]
      decide
    · rw [hk8, numeric_orbit8]
      decide
    · rw [hk9, numeric_orbit9]
      decide
    · rw [hk10, numeric_orbit10]
      decide
    · rw [hk11, numeric_orbit11]
      decide
    · rw [hk12, numeric_orbit12]
      decide
    · rw [hk13, numeric_orbit13]
      decide
    · rw [hk14, numeric_orbit14]
      decide
    · rw [hk15, numeric_orbit15]
      decide
    · rw [hk16, numeric_orbit16]
      decide

#print axioms P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.numeric_first_palindrome_at_seventeen

theorem seven_predecessors_and_residues_do_not_exclude_forward_terminal :
    ¬ (∀ (n : Nat) (d f : Nat → Nat) (L : Nat), Canonical n d L →
      (∀ i : Fin L, columnSum d L i.val = f i.val) →
      n % 11 = 0 → n % 9 = 7 → Admissible L f →
      (∀ k : Fin 7,
        carry (iterPairs f L k.val).2 (iterPairs f L k.val).1 =
          ([0, 0, 1, 0, 0, 1, 0] : List Nat).getD k.val 0) →
      (∀ i : Fin 11,
        (iterPairs f L 7).2 i.val = ([7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9] : List Nat).getD i.val 0) →
      carry (iterPairs f L 7).2 ((iterPairs f L 7).1 - 6) = 1 →
      (∀ k : Fin 9,
        carry (iterPairs f L (7 + k.val)).2 (iterPairs f L (7 + k.val)).1 =
          ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0) →
      (∀ k : Fin 7,
        (iterPairs f L (7 + k.val)).2 0 =
          ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
        (iterPairs f L (7 + k.val)).2 1 =
          ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0) →
      ¬ (∀ i, i < (iterPairs f L 16).1 → (iterPairs f L 16).2 i ≤ 9)) := by
  intro hall
  rcases residue_zero_ancestor_numeral_realizes_columns with ⟨hcanonical, hfold, hmod11, hmod9⟩
  rcases seven_predecessor_nine_step_window with
    ⟨ha, hincoming, _hwidth7, hprefix, hupper, hclock, hheads, _hwidth16, hterminal⟩
  exact hall 3049191999135602001740806000 initialDigits initialColumns 28
    hcanonical hfold hmod11 hmod9 ha hincoming hprefix hupper hclock hheads hterminal

#print axioms P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness.seven_predecessors_and_residues_do_not_exclude_forward_terminal

end P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness
