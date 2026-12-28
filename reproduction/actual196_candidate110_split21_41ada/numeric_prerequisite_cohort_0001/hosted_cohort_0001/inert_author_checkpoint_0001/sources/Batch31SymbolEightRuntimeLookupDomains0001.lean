import P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightNumericSupplier0001

/-! Source-only interface for the direct array accesses in the frozen JavaScript
supplier. This adds row-shape and stored-trie-run obligations, not another
transition-range certificate, physical-table proof, or word evaluation.

The JSON/literal identity comparison is a separate static receipt. This module
does not formalize JSON.parse, JavaScript Number arithmetic, a new labeling,
or the search engine. All new endpoints remain UNCOMPILED. -/
namespace Agent104.DFASafety.NativeRefinements.Batch31SymbolEightRuntimeLookupDomains0001

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rowsHaveWidth19 (rows : Array (Array Nat)) : Bool :=
  rows.all fun row => decide (row.size = 19)

/-- Only dimensions and the 26 stored fallback indices are newly certified.
The transition-target bounds remain the existing, separate correspondence API. -/
theorem runtime_table_shapes_checked :
    UniformResidueParityData0001.stateCoordinates.size = 994 ∧
    UniformResidueParityData0001.transitions.size = 994 ∧
    rowsHaveWidth19 UniformResidueParityData0001.transitions = true ∧
    UniformProfileArithmeticData0001.profileTransitions.size = 493 ∧
    rowsHaveWidth19 UniformProfileArithmeticData0001.profileTransitions = true ∧
    ThirdPreimageMinimization0001.quotientTransitions.size = 5817 ∧
    rowsHaveWidth19 ThirdPreimageMinimization0001.quotientTransitions = true ∧
    PositiveTrieThirdProfileCandidate0001.baseRuns.size = 26 ∧
    (∀ i : Fin 26,
      PositiveTrieThirdProfileCandidate0001.baseRuns.getD i.val 0 < 31356317454) ∧
    CertifiedPositivePrefixIsolation0001.childTable.size = 26 ∧
    (∀ i : Fin 26,
      (CertifiedPositivePrefixIsolation0001.childTable.getD i.val #[]).size = 19) := by
  decide +kernel

private theorem row_width {rows : Array (Array Nat)}
    (h : rowsHaveWidth19 rows = true) (i : Nat) (hi : i < rows.size) :
    (rows.getD i #[]).size = 19 := by
  change rows.all (fun row => decide (row.size = 19)) = true at h
  have he : decide ((rows.getD i #[]).size = 19) = true := by
    simpa only [Array.getD, dif_pos hi] using (Array.all_eq_true.mp h i hi)
  exact of_decide_eq_true he

/-- Every direct table lookup made by the supplier has a valid index under its
actual state/symbol guard. The fresh-trie lookup is conditional, exactly as in
the JavaScript branch. No assertion is made outside that legal runtime domain. -/
theorem runtime_lookup_domains (q symbol : Nat)
    (hq : q < Batch31SymbolEightNumericSupplier0001.baseStates)
    (ha : symbol < 19) :
    let t := NineAliasTupleCandidate0001.baseState (q / 5)
    let p := PositiveTrieThirdProfileCandidate0001.project t
    let old := UniformThirdProfileArithmeticData0001.oldOf p
    let b := UniformProfileArithmeticData0001.baseOf old
    let g := UniformProfileArithmeticData0001.profileOf old
    let u := UniformThirdProfileArithmeticData0001.thirdOf p
    b < UniformResidueParityData0001.stateCoordinates.size ∧
    b < UniformResidueParityData0001.transitions.size ∧
    symbol < (UniformResidueParityData0001.transitions.getD b #[]).size ∧
    g < UniformProfileArithmeticData0001.profileTransitions.size ∧
    symbol < (UniformProfileArithmeticData0001.profileTransitions.getD g #[]).size ∧
    u < ThirdPreimageMinimization0001.quotientTransitions.size ∧
    symbol < (ThirdPreimageMinimization0001.quotientTransitions.getD u #[]).size ∧
    (t < 26 →
      t < PositiveTrieThirdProfileCandidate0001.baseRuns.size ∧
      t < CertifiedPositivePrefixIsolation0001.childTable.size ∧
      symbol < (CertifiedPositivePrefixIsolation0001.childTable.getD t #[]).size) := by
  rcases runtime_table_shapes_checked with
    ⟨hcoords, hbase, hbaseWidth, hprofile, hprofileWidth, hthird,
      hthirdWidth, hstored, hstoredRange, hchildren, hchildrenWidth⟩
  rw [Batch31SymbolEightNumericSupplier0001.base_capacity] at hq
  let t := NineAliasTupleCandidate0001.baseState (q / 5)
  let p := PositiveTrieThirdProfileCandidate0001.project t
  let old := UniformThirdProfileArithmeticData0001.oldOf p
  let b := UniformProfileArithmeticData0001.baseOf old
  let g := UniformProfileArithmeticData0001.profileOf old
  let u := UniformThirdProfileArithmeticData0001.thirdOf p
  have ht : t < 31356317480 := by
    change ((q / 5 / 32) / 3) / 398 < 31356317480
    omega
  have hp : p < 31356317454 := by
    change PositiveTrieThirdProfileCandidate0001.project t < 31356317454
    unfold PositiveTrieThirdProfileCandidate0001.project
    by_cases hfresh : t < 26
    · rw [if_pos hfresh]
      exact hstoredRange ⟨t, hfresh⟩
    · rw [if_neg hfresh]
      omega
  have hold : old < 5390462 := by
    change p / 5817 < 5390462
    omega
  have hb : b < 994 := by
    change old / (493 * 11) < 994
    omega
  have hg : g < 493 := by
    change (old / 11) % 493 < 493
    exact Nat.mod_lt _ (by decide)
  have hu : u < 5817 := by
    change p % 5817 < 5817
    exact Nat.mod_lt _ (by decide)
  have hbc : b < UniformResidueParityData0001.stateCoordinates.size := by omega
  have hbt : b < UniformResidueParityData0001.transitions.size := by omega
  have hgt : g < UniformProfileArithmeticData0001.profileTransitions.size := by omega
  have hut : u < ThirdPreimageMinimization0001.quotientTransitions.size := by omega
  have hbw := row_width hbaseWidth b hbt
  have hgw := row_width hprofileWidth g hgt
  have huw := row_width hthirdWidth u hut
  change
    b < UniformResidueParityData0001.stateCoordinates.size ∧
    b < UniformResidueParityData0001.transitions.size ∧
    symbol < (UniformResidueParityData0001.transitions.getD b #[]).size ∧
    g < UniformProfileArithmeticData0001.profileTransitions.size ∧
    symbol < (UniformProfileArithmeticData0001.profileTransitions.getD g #[]).size ∧
    u < ThirdPreimageMinimization0001.quotientTransitions.size ∧
    symbol < (ThirdPreimageMinimization0001.quotientTransitions.getD u #[]).size ∧
    (t < 26 →
      t < PositiveTrieThirdProfileCandidate0001.baseRuns.size ∧
      t < CertifiedPositivePrefixIsolation0001.childTable.size ∧
      symbol < (CertifiedPositivePrefixIsolation0001.childTable.getD t #[]).size)
  refine ⟨hbc, hbt, ?_, hgt, ?_, hut, ?_, ?_⟩
  · omega
  · omega
  · omega
  · intro hfresh
    have htw : (CertifiedPositivePrefixIsolation0001.childTable.getD t #[]).size = 19 :=
      hchildrenWidth ⟨t, hfresh⟩
    exact ⟨by omega, by omega, by omega⟩

#print axioms runtime_table_shapes_checked
#print axioms runtime_lookup_domains
end Agent104.DFASafety.NativeRefinements.Batch31SymbolEightRuntimeLookupDomains0001
