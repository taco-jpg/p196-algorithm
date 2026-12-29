import P196.FoldedDFAMonitor.Original196DepthFourTailObstruction0001

/-!
# Exact filter2 table equalities for the depth-four tail obstruction

The 36 ordered rows below are the exact published filter2.dfa rows. Each row
retains its mask followed by all 19 destinations. The mask is stored without
interpreting any center-slot convention. Only the transition destinations and
initial state 0 are used in the four concrete run proofs.

This module discharges the two filter-equality hypotheses of the imported
obstruction. The base-rank and legal-word reconstruction hypotheses remain
explicit. It asserts neither an accepted certificate nor the original196
conjecture, and does not certify a particular discovered base graph.
-/

namespace Agent104.DFASafety.Original196Filter2ExactTailBridge0001

open Agent107.FoldedDFA
open Agent104.DFASafety.SparseCertificate0001
open Agent104.DFASafety.SparseSafetySink0001
open Agent104.DFASafety.BoundedCompletionTail0001

/-- Exact row order and both components of the 36-row published filter. -/
def filter2Rows : List (Nat × List Nat) := [
  (0, [1, 2, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
  (0, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]),
  (1536, [2, 2, 2, 2, 2, 4, 4, 4, 4, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16]),
  (1920, [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 17, 16, 16, 16, 16, 18, 16, 16, 16]),
  (1984, [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1024, [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 5, 6, 7, 8, 9, 10, 11, 12, 16]),
  (1056, [19, 20, 21, 22, 23, 24, 25, 26, 16, 28, 5, 6, 7, 8, 9, 10, 11, 16, 16]),
  (1568, [19, 20, 21, 22, 23, 24, 25, 16, 16, 28, 5, 6, 7, 8, 9, 10, 16, 16, 16]),
  (1584, [19, 20, 21, 22, 23, 24, 16, 16, 16, 28, 5, 6, 7, 8, 9, 16, 16, 16, 16]),
  (1841, [19, 20, 21, 22, 23, 16, 16, 16, 16, 28, 5, 6, 7, 8, 16, 16, 16, 16, 16]),
  (1849, [19, 20, 21, 22, 16, 16, 16, 16, 16, 28, 5, 6, 7, 16, 16, 16, 16, 16, 16]),
  (1977, [19, 20, 21, 16, 16, 16, 16, 16, 16, 28, 5, 6, 16, 16, 16, 16, 16, 16, 16]),
  (1981, [19, 20, 16, 16, 16, 16, 16, 16, 16, 28, 5, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2045, [19, 16, 16, 16, 16, 16, 16, 16, 16, 28, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1536, [4, 4, 4, 4, 4, 4, 4, 4, 4, 14, 15, 15, 15, 15, 15, 16, 16, 16, 16]),
  (1848, [29, 29, 29, 29, 30, 16, 16, 16, 16, 15, 15, 15, 15, 15, 31, 16, 16, 16, 16]),
  (2047, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2047, [16, 16, 16, 16, 16, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2046, [16, 16, 16, 16, 16, 16, 16, 16, 16, 18, 16, 16, 16, 16, 16, 17, 16, 16, 16]),
  (0, [19, 20, 21, 22, 23, 24, 25, 26, 27, 33, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
  (1024, [19, 20, 21, 22, 23, 24, 25, 26, 27, 16, 5, 6, 7, 8, 9, 10, 11, 12, 16]),
  (1056, [19, 20, 21, 22, 23, 24, 25, 26, 16, 16, 5, 6, 7, 8, 9, 10, 11, 16, 16]),
  (1568, [19, 20, 21, 22, 23, 24, 25, 16, 16, 16, 5, 6, 7, 8, 9, 10, 16, 16, 16]),
  (1584, [19, 20, 21, 22, 23, 24, 16, 16, 16, 16, 5, 6, 7, 8, 9, 16, 16, 16, 16]),
  (1841, [19, 20, 21, 22, 23, 16, 16, 16, 16, 16, 5, 6, 7, 8, 16, 16, 16, 16, 16]),
  (1849, [19, 20, 21, 22, 16, 16, 16, 16, 16, 16, 5, 6, 7, 16, 16, 16, 16, 16, 16]),
  (1977, [19, 20, 21, 16, 16, 16, 16, 16, 16, 16, 5, 6, 16, 16, 16, 16, 16, 16, 16]),
  (1981, [19, 20, 16, 16, 16, 16, 16, 16, 16, 16, 5, 16, 16, 16, 16, 16, 16, 16, 16]),
  (62, [16, 16, 16, 16, 16, 16, 16, 16, 16, 28, 5, 6, 7, 8, 9, 10, 11, 12, 13]),
  (1584, [29, 29, 29, 29, 29, 16, 16, 16, 16, 34, 15, 15, 15, 15, 15, 16, 16, 16, 16]),
  (2032, [29, 29, 29, 29, 29, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2041, [29, 29, 29, 29, 30, 16, 16, 16, 16, 31, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2044, [32, 16, 16, 16, 16, 35, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (2045, [19, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16]),
  (1599, [16, 16, 16, 16, 16, 16, 16, 16, 16, 34, 15, 15, 15, 15, 15, 16, 16, 16, 16]),
  (1983, [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 16, 16, 16, 16, 18, 16, 16, 16])
]

/-- Total lookup. Defaults outside the table are explicit and are not used by
the four legal words below. Masks are not consulted. -/
def filter2Step (state symbol : Nat) : Nat :=
  ((filter2Rows.getD state (0, [])).2).getD symbol 0

/-- The published filter's transition run from its initial state 0. -/
def filter2Run (xs : List Nat) : Nat :=
  xs.foldl filter2Step 0

theorem filter2_run_A :
    filter2Run [7, 16, 14, 6, 1] = 16 := by
  rfl

theorem filter2_run_U :
    filter2Run [5, 15, 15, 15, 5] = 16 := by
  rfl

theorem filter2_run_V :
    filter2Run [11, 11, 12, 11, 11] = 6 := by
  rfl

theorem filter2_run_B :
    filter2Run [11, 0, 0, 0, 11] = 6 := by
  rfl

/-- Both exact current-filter equalities needed by the same-length obstruction. -/
theorem filter2_alias_equalities :
    filter2Run [7, 16, 14, 6, 1] = filter2Run [5, 15, 15, 15, 5] ∧
    filter2Run [11, 11, 12, 11, 11] = filter2Run [11, 0, 0, 0, 11] := by
  exact ⟨filter2_run_A.trans filter2_run_U.symm,
    filter2_run_V.trans filter2_run_B.symm⟩

/-- The exact filter leaves only the base-coordinate and reconstruction
obligations. The length-only coordinate is arbitrary, and all labels and
candidate certificate rows remain universally quantified. -/
theorem depth_four_filter2_no_sink_certificate
    {N B : Nat} {L : Type} (M : DFA N)
    (C : BoundedDepthCoordinate M B 4)
    (lengthCoordinate : Nat → L)
    (rebuild : Fin B → Nat → L → Fin N)
    (factor : ∀ xs : List Nat, LegalPairWord xs →
      M.run M.start xs =
        rebuild (C.base (M.run M.start xs)) (filter2Run xs)
          (lengthCoordinate xs.length))
    (productRows : List (ProductRow N))
    (safetyRows : List (SafetyRow N)) :
    checkCertificate196WithSink M productRows safetyRows ≠ true := by
  exact Original196DepthFourTailObstruction0001.depth_four_tail_no_sink_certificate
    M C filter2Run lengthCoordinate rebuild factor
    filter2_alias_equalities.1 filter2_alias_equalities.2 productRows safetyRows

#print axioms filter2_run_A
#print axioms filter2_run_U
#print axioms filter2_run_V
#print axioms filter2_run_B
#print axioms filter2_alias_equalities
#print axioms depth_four_filter2_no_sink_certificate

end Agent104.DFASafety.Original196Filter2ExactTailBridge0001
