import P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate
open SevenColumn SevenColumn.Certificate
open P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate
example : prefixPredecessors root=[finiteParent,growingParent] := exact_root_predecessors
example : CheckedRows rankTree prefixPredecessors := checked_rows
example : rankTree.All (fun p _r => p.length=5 ∧
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict p=true) := checked_widths
example : lookup rankTree finiteParent=some 1 := parent_rank
#print axioms P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate.exact_root_predecessors
#print axioms P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate.parent_rank
