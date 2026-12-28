import P196.Direct196Nongrowth.FirstJSixColumnActualOSupplier
import P196.Direct196Nongrowth.FirstJSixColumnImmediatePCuts

/-! SOURCE_ONLY_UNCOMPILED.
Actual O/P predecessors with both width phases and all saved pair correlations.
The second endpoint uses the same constructed O and P witnesses and proves the
combined one-column width increase. No global occurrence or new guard is assumed. -/
namespace Direct196Nongrowth.FirstJSixColumnActualPSupplier
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediatePCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem pair_outers (p q : Word)
    (h : (p, q) ∈ survivingOPPairs) :
    (p.headD 0 = 4 ∧ q.headD 0 = 13) ∨
    (p.headD 0 = 17 ∧ q.headD 0 = 8) := by
  have hc : survivingOPPairs.all
      (fun pq => decide ((pq.1.headD 0 = 4 ∧ pq.2.headD 0 = 13) ∨
        (pq.1.headD 0 = 17 ∧ pq.2.headD 0 = 8))) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)

private theorem o_target_of_n_pair (p q : Word)
    (h : (p, q) ∈ FirstJSixColumnImmediateOCuts.survivingNOPairs) :
    q ∈ twentyThreeOTargets := by
  have hc : FirstJSixColumnImmediateOCuts.survivingNOPairs.all
      (fun pq => decide (pq.2 ∈ twentyThreeOTargets)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)

theorem numeric196_O_has_mixed_P
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ twentyThreeOTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingOPPairs ∧
      ((columnSum d L 0 = 4 ∧ columnSum e N 0 = 13 ∧
          carry (columnSum e N) N = 1 ∧ N + 1 = L) ∨
       (columnSum d L 0 = 17 ∧ columnSum e N 0 = 8 ∧
          carry (columnSum e N) N = 0 ∧ N = L)) := by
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
  have hPair := numeric196_O_predecessor_supported
    (t - 1) (by omega) e N he (wordPrefix (columnSum d L) 6) hTarget hPred
  have hOuters := pair_outers
    (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPair
  have hPhase :
      (columnSum d L 0 = 4 ∧ columnSum e N 0 = 13 ∧
          carry (columnSum e N) N = 1 ∧ N + 1 = L) ∨
      (columnSum d L 0 = 17 ∧ columnSum e N 0 = 8 ∧
          carry (columnSum e N) N = 0 ∧ N = L) := by
    rcases hOuters with hFour | hSeventeen
    · change columnSum d L 0 = 4 ∧ columnSum e N 0 = 13 at hFour
      have hGrow : carry (columnSum e N) N = 1 :=
        OverflowNormalizationNine.outer_large_overflow
          (columnSum e N) N hAdm (by omega)
      have hExactWidth : N + 1 = L := by
        simpa [nextWidth, hGrow] using hWidth
      exact Or.inl ⟨hFour.1, hFour.2, hGrow, hExactWidth⟩
    · change columnSum d L 0 = 17 ∧ columnSum e N 0 = 8 at hSeventeen
      have hZero : carry (columnSum e N) N = 0 := by
        rcases actual_overflow_cases e N he.2.1 with hc | hc
        · exact hc
        · have hOverflow := next_column_overflow_outer (columnSum e N) N he.1 hc
          have hCol0 := hCols 0 (by omega)
          rw [hCol0, hSeventeen.1, hSeventeen.2] at hOverflow
          omega
      have hExactWidth : N = L := by
        simpa [nextWidth, hZero] using hWidth
      exact Or.inr ⟨hSeventeen.1, hSeventeen.2, hZero, hExactWidth⟩
  exact ⟨e, N, he, hN, hWidth, hCols, hPred, hPair, hPhase⟩

theorem numeric196_N_has_two_step_P
    (t : Nat) (ht : 56 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 8 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ FirstJSixColumnImmediateOCuts.sevenNTargets) :
    ∃ e N p M, Canonical (orbit 196 (t - 1)) e N ∧
      Canonical (orbit 196 (t - 2)) p M ∧
      7 ≤ N ∧ 6 ≤ M ∧
      nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈
        FirstJSixColumnImmediateOCuts.survivingNOPairs ∧
      wordPrefix (columnSum e N) 6 ∈ twentyThreeOTargets ∧
      ((columnSum e N 0 = 4 ∧ carry (columnSum e N) N = 0 ∧ N = L) ∨
       (columnSum e N 0 = 17 ∧ carry (columnSum e N) N = 1 ∧ N + 1 = L)) ∧
      nextWidth (columnSum p M) M = N ∧
      (∀ i, i < N → nextColumns (columnSum p M) M i = columnSum e N i) ∧
      wordPrefix (columnSum p M) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum e N) 6) ∧
      (wordPrefix (columnSum e N) 6, wordPrefix (columnSum p M) 6) ∈ survivingOPPairs ∧
      ((columnSum e N 0 = 4 ∧ columnSum p M 0 = 13 ∧
          carry (columnSum p M) M = 1 ∧ M + 1 = N) ∨
       (columnSum e N 0 = 17 ∧ columnSum p M 0 = 8 ∧
          carry (columnSum p M) M = 0 ∧ M = N)) ∧
      M + 1 = L := by
  obtain ⟨e, N, he, hN6, hWidthO, hColsO, hPredO, hPairNO, hPhaseO⟩ :=
    FirstJSixColumnActualOSupplier.numeric196_N_has_mixed_O
      t ht d L hd (by omega) hTarget
  have hWidthBound : L ≤ N + 1 := by
    rw [← hWidthO]
    unfold nextWidth
    split <;> omega
  have hN7 : 7 ≤ N := by omega
  have hOTarget := o_target_of_n_pair
    (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPairNO
  obtain ⟨p, M, hp0, hM, hWidthP, hColsP, hPredP, hPairOP, hPhaseP⟩ :=
    numeric196_O_has_mixed_P (t - 1) (by omega) e N he hN7 hOTarget
  have hClock2 : (t - 1) - 1 = t - 2 := by omega
  have hp : Canonical (orbit 196 (t - 2)) p M := by
    simpa only [hClock2] using hp0
  have hUnified : M + 1 = L := by
    rcases hPhaseO with hO4 | hO17
    · rcases hPhaseP with hP4 | hP17
      · exact hP4.2.2.2.trans hO4.2.2
      · have hFour := hO4.1
        have hSeventeen := hP17.1
        omega
    · rcases hPhaseP with hP4 | hP17
      · have hSeventeen := hO17.1
        have hFour := hP4.1
        omega
      · rw [hP17.2.2.2]
        exact hO17.2.2
  exact ⟨e, N, p, M, he, hp, hN7, hM, hWidthO, hColsO, hPredO, hPairNO,
    hOTarget, hPhaseO, hWidthP, hColsP, hPredP, hPairOP, hPhaseP, hUnified⟩

#print axioms numeric196_O_has_mixed_P
#print axioms numeric196_N_has_two_step_P
end Direct196Nongrowth.FirstJSixColumnActualPSupplier
