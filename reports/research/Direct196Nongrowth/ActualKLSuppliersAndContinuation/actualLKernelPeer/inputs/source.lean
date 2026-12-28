import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.FirstJSixColumnLFourExclusion
import P196.Agent104P620Witness.ActualPrefix
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED. Actual nongrowing predecessor of the three retained first-J K prefixes. The three saved rows are verified only for fast membership coverage; no ordered predecessor equality or new inverse search is asserted. Preserve all SAME canonical widths, maps and pair correlations. -/
namespace Direct196Nongrowth.FirstJSixColumnActualLSupplier
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def savedRows : List (Word × List Word) :=
  [([15,7,6,4,9,17], [[7,13,12,11,14,8]]),
   ([15,7,6,4,9,18], [[7,13,12,11,14,8]]),
   ([15,7,6,4,9,9], [[7,13,12,11,14,4], [7,13,12,11,14,9]])]

def threeKTargets : List Word := savedRows.map Prod.fst

def survivingKLPairs : List (Word × Word) :=
  [([15,7,6,4,9,17], [7,13,12,11,14,8]),
   ([15,7,6,4,9,18], [7,13,12,11,14,8]),
   ([15,7,6,4,9,9], [7,13,12,11,14,9])]

theorem checked_coverage :
    savedRows.all (fun row =>
      (SevenColumn.fastPrefixPredecessors row.1).all
        (fun q => decide (q ∈ row.2))) = true := by
  decide +kernel

private theorem predecessor_covered (p q : Word)
    (hp : p ∈ threeKTargets) (hq : q ∈ SevenColumn.prefixPredecessors p) :
    ∃ qs : List Word, (p, qs) ∈ savedRows ∧ q ∈ qs := by
  change p ∈ savedRows.map Prod.fst at hp
  obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hp
  have hCoverage := (List.all_eq_true.mp checked_coverage) row hRow
  have hFast : q ∈ SevenColumn.fastPrefixPredecessors row.1 :=
    (SevenColumn.fastPrefixPredecessors_mem_iff).mpr hq
  have hMember : q ∈ row.2 :=
    of_decide_eq_true ((List.all_eq_true.mp hCoverage) q hFast)
  exact ⟨row.2, hRow, hMember⟩

private theorem surviving_pair (p q : Word)
    (hp : p ∈ threeKTargets) (hq : q ∈ SevenColumn.prefixPredecessors p)
    (hNoFour : q ≠ [7,13,12,11,14,4]) :
    (p, q) ∈ survivingKLPairs := by
  obtain ⟨qs, hRow, hMember⟩ := predecessor_covered p q hp hq
  have hAllowed : savedRows.all (fun row => row.2.all
      (fun q => decide (q = [7,13,12,11,14,4] ∨
        (row.1, q) ∈ survivingKLPairs))) = true := by decide
  have hRowAllowed := (List.all_eq_true.mp hAllowed) (p, qs) hRow
  have hEither : q = [7,13,12,11,14,4] ∨ (p, q) ∈ survivingKLPairs :=
    of_decide_eq_true ((List.all_eq_true.mp hRowAllowed) q hMember)
  rcases hEither with hFour | hPair
  · exact False.elim (hNoFour hFour)
  · exact hPair

private theorem pair_outers (p q : Word)
    (h : (p, q) ∈ survivingKLPairs) : p.headD 0 = 15 ∧ q.headD 0 = 7 := by
  have hc : survivingKLPairs.all
      (fun pq => decide (pq.1.headD 0 = 15 ∧ pq.2.headD 0 = 7)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) (p, q) h)

theorem numeric196_growing_K_has_nongrowing_L
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 7 ≤ L)
    (hK : wordPrefix (columnSum d L) 6 ∈ threeKTargets) :
    ∃ e N, Canonical (orbit 196 (t - 1)) e N ∧
      6 ≤ N ∧ nextWidth (columnSum e N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i) ∧
      wordPrefix (columnSum e N) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) ∧
      (wordPrefix (columnSum d L) 6, wordPrefix (columnSum e N) 6) ∈
        survivingKLPairs ∧
      columnSum e N 0 = 7 ∧ carry (columnSum e N) N = 0 ∧ N = L := by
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
  have hNoFour := Direct196Nongrowth.FirstJSixColumnLFourExclusion.numeric196_after53_no_L_four
    (t - 1) (by omega) e N he
  have hPair := surviving_pair
    (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hK hPred hNoFour
  have hOuters := pair_outers
    (wordPrefix (columnSum d L) 6) (wordPrefix (columnSum e N) 6) hPair
  have hKOuter := hOuters.1
  change columnSum d L 0 = 15 at hKOuter
  have hOuter := hOuters.2
  change columnSum e N 0 = 7 at hOuter
  have hZero : carry (columnSum e N) N = 0 := by
    rcases actual_overflow_cases e N he.2.1 with hc | hc
    · exact hc
    · have hOverflow := next_column_overflow_outer (columnSum e N) N he.1 hc
      have hCol0 := hCols 0 (by omega)
      rw [hCol0, hKOuter, hOuter] at hOverflow
      omega
  have hExactWidth : N = L := by
    simpa [nextWidth, hZero] using hWidth
  exact ⟨e, N, he, hN, hWidth, hCols, hPred, hPair, hOuter, hZero, hExactWidth⟩

#print axioms checked_coverage
#print axioms numeric196_growing_K_has_nongrowing_L
end Direct196Nongrowth.FirstJSixColumnActualLSupplier
