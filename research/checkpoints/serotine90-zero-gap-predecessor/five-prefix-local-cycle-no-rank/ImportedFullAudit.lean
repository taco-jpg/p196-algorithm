import P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank

open SevenColumn SevenColumn.Certificate
namespace P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank.ImportedFullAudit
set_option autoImplicit false

example
    (tree : RankTree) (checked : CheckedRows tree prefixPredecessors) :
    lookup tree [5,7,12,9,9]=none := by
  exact P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank.checked_local_cycle_no_rank tree checked

#print axioms P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank.checked_local_cycle_no_rank
end P196.Direct196Nongrowth.FiveEarlierPrefixLocalCycleNoRank.ImportedFullAudit
