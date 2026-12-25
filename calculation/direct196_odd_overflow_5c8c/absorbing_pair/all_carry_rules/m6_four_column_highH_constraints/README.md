# Four-column high-H application to saved m6 records

Status: CONDITIONAL_SOURCE_APPLICATION_NATIVE_PENDING. P196 remains unresolved.

The existing HighHFourColumn source22229f6f excludes the exact P/L/K/J/I/H/G/F/E profile in source_provenance.json when the same ten complete physical rows P..D supply four successive binary D coefficients. It uses no R-port premise. Its source and complete audit are frozen in the separate19/19 packet1d3f4d8a, still awaiting native verification.

Exactly four retained merged records match:699,709,751,761. Their finite depth-indexed counterparts are1064,1076,1120,1132. Every match is an unknown outgoing row at depth20 with no queried outgoing edges. Required columns are20,21,22,23; the exact fit guard is23<Wr for every P..D row. The inherited conservative minimum width47 satisfies that inequality. All four binary-coefficient hypotheses remain explicit.

| Structure | Previous conditional unknowns | New conditional unknowns | Target mask7 |
|---|---:|---:|---|
| Merged graph |214|210|14 to10|
| Finite certificate |402|398|20 to16|

No backward rejection is added. The finite boundary remains150 records,15 at mask7; rejected seeds remain269/351. The m5 lane is unchanged. The remaining merged mask7 states comprise six LowG high-H records and four LowH long-continuation records, saved in remaining_mask7_groups.json.

apply_saved.mjs reads only existing graph, certificate and overlay records. It invokes no transition oracle, inverse search, rank query or trajectory computation. Previously published overlays are reused with their exact pins. Counts remain conditional computational bookkeeping until the named Lean source and complete actual-word application are accepted; no closed first-hit frontier is claimed.
