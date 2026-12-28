import P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate

/-! Complete imported interfaces. All five applications have zero caller
arguments; these source audits have not been compiled. -/
open SevenColumn SevenColumn.Certificate
open P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate

example : prefixPredecessors rootFourteen = [[7,1,4,9,17],finiteFourteen] :=
  exact_fourteen_predecessors
example : prefixPredecessors rootNine = [[7,1,4,9,9],[7,1,4,9,14],finiteNine] :=
  exact_nine_predecessors
example : CheckedRows rankTree prefixPredecessors := checked_rows
example : rankTree.All (fun p _r => p.length = 5 ∧
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict p = true) :=
  checked_widths
example : lookup rankTree finiteFourteen = some 2 ∧
    lookup rankTree finiteNine = some 2 := finite_ranks

#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate.exact_fourteen_predecessors
#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate.exact_nine_predecessors
#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate.finite_ranks
