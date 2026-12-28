import P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates

open SevenColumn SevenColumn.Certificate
open P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates
example : CheckedRows rankTree prefixPredecessors := checked_rows
example : rankTree.All (fun p _r => p.length=5 ∧
  P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict p=true) :=
  checked_widths
example : finiteRoots.map (lookup rankTree) = [some 2,some 2,some 4] :=
  root_ranks
example : localCycleEdges.all (fun pq =>
  (prefixPredecessors pq.1).contains pq.2)=true := checked_local_cycle_edges
example : localCycle.headD []=[5,7,12,9,9] ∧
  localCycle.reverse.headD []=[5,7,12,9,9] ∧
  localCycleEdges.length=17 := local_cycle_closed

#print axioms P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.checked_rows
#print axioms P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.checked_widths
#print axioms P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.root_ranks
#print axioms P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.checked_local_cycle_edges
#print axioms P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates.local_cycle_closed
