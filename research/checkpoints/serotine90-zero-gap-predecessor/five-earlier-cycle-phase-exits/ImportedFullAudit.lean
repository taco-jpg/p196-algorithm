import P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate
open SevenColumn SevenColumn.Certificate
open P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate
example : prefixPredecessors root=finiteParents++[growingParent] :=
  exact_root_predecessors
example : CheckedRows rankTree prefixPredecessors := checked_rows
example : rankTree.All (fun p _r => p.length=5 ∧
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict p=true) :=
  checked_widths
example : finiteParents.map (lookup rankTree)=[some 1,some 1] := parent_ranks
#print axioms P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate.exact_root_predecessors
#print axioms P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate.parent_ranks
