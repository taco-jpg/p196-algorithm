import P196.Automata.RootLanguages.AdjacentCounts.Family

/-!
Exact carry-history counts for the time-rooted adjacent-ones family.
All enumerated traces are genuine finite temporal/spatial realizations;
source-prefix and existing-TStep extraction and exact round trips are included.
-/
namespace P196.PaperAdjacentCounts

#print axioms realizes_join
#print axioms realizes_split
#print axioms realizes_pointwise
#print axioms columnsPrefix
#print axioms root_encoding
#print axioms exact_root_count
#print axioms three_history_iff_based
#print axioms three_split
#print axioms three_encoding
#print axioms exact_three_column_count
#print axioms root_carries_determine_history
#print axioms third_carries_determine_history
#print axioms root_pack_roundtrip
#print axioms three_pack_roundtrip
#print axioms source_prefix_root_counted
#print axioms source_prefix_three_counted
#print axioms source_pack_preserves
#print axioms source_root_realization
#print axioms source_three_realization
#print axioms actual_carry_preserved
#print axioms actual_prefix_three_counted
#print axioms actual_prefix_root_counted
#print axioms exact_family_root_count
#print axioms family_root_exists_iff

end P196.PaperAdjacentCounts
