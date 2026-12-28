import P196.Direct196Nongrowth.FirstJSixColumnImmediateNCuts
import P196.Agent104P620Witness.ActualPrefix
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Actual nongrowing predecessor of a retained M prefix. -/
namespace Direct196Nongrowth.FirstJSixColumnActualNSupplier
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
open Direct196Nongrowth.FirstJSixColumnImmediateNCuts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem pair_outers (p q : Word)
    (h : (p, q) ∈ survivingMNPairs) : p.headD 0 = 16 ∧ q.headD 0 = 8 := by
  have hc : survivingMNPairs.all
      (fun pq => decide (pq.1.headD 0 = 16 ∧ pq.2.headD 0 = 8)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)

theorem numeric196_M_has_nongrowing_N
    (t : Nat) (ht : 57 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hTarget : wordPrefix (columnSum d L) 6 ∈ sevenMTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈ survivingMNPairs ∧
      columnSum e N 0 = 8 ∧ carry (columnSum e N) N = 0 ∧ N = L := by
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
  have hPair := numeric196_M_predecessor_supported
    (t - 1) (by omega) e N he (wordPrefix (columnSum d L) 6) hTarget hPred
  have hOuters := pair_outers
    (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPair
  have hMOuter := hOuters.1
  change columnSum d L 0 = 16 at hMOuter
  have hOuter := hOuters.2
  change columnSum e N 0 = 8 at hOuter
  have hZero : carry (columnSum e N) N = 0 := by
    rcases actual_overflow_cases e N he.2.1 with hc | hc
    · exact hc
    · have hOverflow := next_column_overflow_outer (columnSum e N) N he.1 hc
      have hCol0 := hCols 0 (by omega)
      rw [hCol0, hMOuter, hOuter] at hOverflow
      omega
  have hExactWidth : N = L := by
    simpa [nextWidth, hZero] using hWidth
  exact ⟨e, N, he, hN, hWidth, hCols, hPred, hPair, hOuter, hZero, hExactWidth⟩

#print axioms numeric196_M_has_nongrowing_N
end Direct196Nongrowth.FirstJSixColumnActualNSupplier
