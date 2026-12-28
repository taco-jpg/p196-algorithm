import P196.Direct196Nongrowth.Actual196VariableWidthRank

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open NormalizationBridge SevenColumnProjection SevenColumn.Certificate
open Agent124.PrefixK Agent124.PrefixR Agent124.Forward Sprint.Agent02
open Direct196Nongrowth.Actual196VariableWidthRank

example
    (tree : RankTree) (k : Nat)
    (hRows : CheckedRows tree SevenColumn.prefixPredecessors)  : RowsClosed k (lookup tree) := by
  exact @Direct196Nongrowth.Actual196VariableWidthRank.checked_prefix_rows_closed tree k hRows

example
    (tree : RankTree) (k : Nat) (hk1 : 1 ≤ k) (hk24 : k ≤ 24)
    (hRows : CheckedRows tree SevenColumn.prefixPredecessors)
    (t : Nat) (ht : 50 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (r : Nat)
    (hRank : lookup tree (wordPrefix (columnSum d L) k) = some r)  : t - 50 ≤ r := by
  exact @Direct196Nongrowth.Actual196VariableWidthRank.numeric196_time_le_rank tree k hk1 hk24 hRows t ht d L hd r hRank

#print axioms Direct196Nongrowth.Actual196VariableWidthRank.checked_prefix_rows_closed
#print axioms Direct196Nongrowth.Actual196VariableWidthRank.numeric196_time_le_rank
