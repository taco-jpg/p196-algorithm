import P196.Direct196Nongrowth.FirstJSixColumnImmediateQCuts
import P196.Agent104P620Witness.ActualPrefix
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Actual Q predecessor of the supplied SAME canonical P row.
The final85-pair literal supplies all three head phases and the exact two
current-P words in the growing-Q branch. No saved phase label is a premise.
-/ 
namespace Direct196Nongrowth.FirstJSixColumnActualQSupplier
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateQCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem pair_phases (p q : Word)
    (h : (p, q) ∈ survivingPQPairs) :
    (p.headD 0 = 13 ∧ q.headD 0 = 6) ∨
    (p.headD 0 = 8 ∧ q.headD 0 = 4) ∨
    (p.headD 0 = 8 ∧ q.headD 0 = 17 ∧
      (p = [8,14,13,6,16,7] ∨ p = [8,14,13,9,4,2])) := by
  have hc : survivingPQPairs.all
      (fun pq => decide (
        (pq.1.headD 0 = 13 ∧ pq.2.headD 0 = 6) ∨
        (pq.1.headD 0 = 8 ∧ pq.2.headD 0 = 4) ∨
        (pq.1.headD 0 = 8 ∧ pq.2.headD 0 = 17 ∧
          (pq.1 = [8,14,13,6,16,7] ∨ pq.1 = [8,14,13,9,4,2])))) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)

theorem numeric196_P_has_mixed_Q
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ fortyThreePTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingPQPairs ∧
      ((columnSum d L 0 = 13 ∧ columnSum e N 0 = 6 ∧
          carry (columnSum e N) N = 0 ∧ N = L) ∨
       (columnSum d L 0 = 8 ∧ columnSum e N 0 = 4 ∧
          carry (columnSum e N) N = 0 ∧ N = L) ∨
       (columnSum d L 0 = 8 ∧ columnSum e N 0 = 17 ∧
          carry (columnSum e N) N = 1 ∧ N + 1 = L ∧
          (wordPrefix (columnSum d L) 6 = [8,14,13,6,16,7] ∨
           wordPrefix (columnSum d L) 6 = [8,14,13,9,4,2]))) := by
  obtain ⟨e, N, he⟩ := DecimalDigits.canonical_exists
    (orbit 196 (t - 1)) (DecimalDigits.orbit_positive 196 (by decide) (t - 1))
  have hClock : (t - 1) + 1 = t := by omega
  have hStep : step (orbit 196 (t - 1)) = orbit 196 t := by
    calc
      step (orbit 196 (t - 1)) = orbit 196 ((t - 1) + 1) := rfl
      _ = orbit 196 t := congrArg (orbit 196) hClock
  have hdStep : Canonical (step (orbit 196 (t - 1))) d L := by
    rw [hStep]
    exact hd
  obtain ⟨nextDigits, hNextCan, hNextCols⟩ :=
    representation_next (orbit 196 (t - 1)) e (columnSum e N) N
      he (fun _ _ => rfl)
  obtain ⟨hWidth, hSameCols⟩ :=
    DecimalPrefixObstruction.canonical_columns_agree
      (step (orbit 196 (t - 1))) nextDigits d
      (nextWidth (columnSum e N) N) L hNextCan hdStep
  have hCols : ∀ i, i < L →
      nextColumns (columnSum e N) N i = columnSum d L i := by
    intro i hi
    exact (hNextCols i (by omega)).symm.trans (hSameCols i (by omega))
  have hWidthBound : L ≤ N + 1 := by
    rw [← hWidth]
    unfold nextWidth
    split <;> omega
  have hN : 6 ≤ N := by omega
  have hAdm : Admissible N (columnSum e N) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) e N he
  have hPrefixSame :
      wordPrefix (nextColumns (columnSum e N) N) 6 =
        wordPrefix (columnSum d L) 6 := by
    change
      [nextColumns (columnSum e N) N 0, nextColumns (columnSum e N) N 1,
       nextColumns (columnSum e N) N 2, nextColumns (columnSum e N) N 3,
       nextColumns (columnSum e N) N 4, nextColumns (columnSum e N) N 5] =
      [columnSum d L 0, columnSum d L 1, columnSum d L 2,
       columnSum d L 3, columnSum d L 4, columnSum d L 5]
    rw [hCols 0 (by omega), hCols 1 (by omega), hCols 2 (by omega),
      hCols 3 (by omega), hCols 4 (by omega), hCols 5 (by omega)]
  have hPred : wordPrefix (columnSum e N) 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) := by
    have h := SevenColumnProjection.actual_mem_prefixPredecessors
      (columnSum e N) N 6 hAdm (by decide) hN
    rw [hPrefixSame] at h
    exact h
  have hPair := numeric196_P_predecessor_supported
    (t - 1) (by omega) e N he (wordPrefix (columnSum d L) 6) hTarget hPred
  have hPhases := pair_phases
    (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPair
  have hPhase :
      (columnSum d L 0 = 13 ∧ columnSum e N 0 = 6 ∧
          carry (columnSum e N) N = 0 ∧ N = L) ∨
      (columnSum d L 0 = 8 ∧ columnSum e N 0 = 4 ∧
          carry (columnSum e N) N = 0 ∧ N = L) ∨
      (columnSum d L 0 = 8 ∧ columnSum e N 0 = 17 ∧
          carry (columnSum e N) N = 1 ∧ N + 1 = L ∧
          (wordPrefix (columnSum d L) 6 = [8,14,13,6,16,7] ∨
           wordPrefix (columnSum d L) 6 = [8,14,13,9,4,2])) := by
    rcases hPhases with hSix | hFour | hSeventeen
    · change columnSum d L 0 = 13 ∧ columnSum e N 0 = 6 at hSix
      have hZero : carry (columnSum e N) N = 0 := by
        rcases actual_overflow_cases e N he.2.1 with hc | hc
        · exact hc
        · have hOverflow := next_column_overflow_outer (columnSum e N) N he.1 hc
          have hCol0 := hCols 0 (by omega)
          rw [hCol0, hSix.1, hSix.2] at hOverflow
          omega
      have hExactWidth : N = L := by
        simpa [nextWidth, hZero] using hWidth
      exact Or.inl ⟨hSix.1, hSix.2, hZero, hExactWidth⟩
    · change columnSum d L 0 = 8 ∧ columnSum e N 0 = 4 at hFour
      have hZero : carry (columnSum e N) N = 0 := by
        rcases actual_overflow_cases e N he.2.1 with hc | hc
        · exact hc
        · have hOverflow := next_column_overflow_outer (columnSum e N) N he.1 hc
          have hCol0 := hCols 0 (by omega)
          rw [hCol0, hFour.1, hFour.2] at hOverflow
          omega
      have hExactWidth : N = L := by
        simpa [nextWidth, hZero] using hWidth
      exact Or.inr (Or.inl ⟨hFour.1, hFour.2, hZero, hExactWidth⟩)
    · change columnSum d L 0 = 8 ∧ columnSum e N 0 = 17 ∧
        (wordPrefix (columnSum d L) 6 = [8,14,13,6,16,7] ∨
         wordPrefix (columnSum d L) 6 = [8,14,13,9,4,2]) at hSeventeen
      have hGrow : carry (columnSum e N) N = 1 :=
        OverflowNormalizationNine.outer_large_overflow
          (columnSum e N) N hAdm (by omega)
      have hExactWidth : N + 1 = L := by
        simpa [nextWidth, hGrow] using hWidth
      exact Or.inr (Or.inr
        ⟨hSeventeen.1, hSeventeen.2.1, hGrow, hExactWidth, hSeventeen.2.2⟩)
  exact ⟨e, N, he, hN, hWidth, hCols, hPred, hPair, hPhase⟩

#print axioms numeric196_P_has_mixed_Q
end Direct196Nongrowth.FirstJSixColumnActualQSupplier
