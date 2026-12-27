# Fifteen-row first-seven prefix computation

Status: COMPLETE_SEVEN_COLUMN_COMPUTATION_NOT_KERNEL_COVERAGE. The Lean lookup certificate is SOURCE_ONLY_UNCOMPILED. P196 remains undecided.

The four fixed tails0100,0110,0111,1000 extend growth00011000100. Every computation begins from all fifteen initial states, uses the exact original row candidate domain x=0..18 and b=0..1, and consumes [11,11,0,0,0,0,0]. It does not append a new row only to one selected fourteen-row representative.

After column6, the projected first fourteen whole state codes must occur in the exact selected initial sets from1f281945 (48/40/42 states). This is an explicit inherited computational filter, not a new theorem of arbitrary-path coverage.

The oldest fifteenth-row first-three word is checked against the unchanged4194-entry tree at column3. The word code is retained in merge keys through columns1 and2, so guard decisions precede cross-prefix merging. Raw and guarded path weights remain separate thereafter. The0100 guard removes20 final raw-only states; its final counts are2556 raw and2536 guarded. The0111 guard removes16 paths at column3, but those paths have no column4 continuation.

Complete seven-step representatives are stored losslessly using cut6 parent histories plus each endpoint's column7 inputs and full final state. Every raw and guarded reconstruction was checked byte-for-byte against the complete enumerator history. Direct original Transition/nextState/emit formulas checked2,170,140 row points across20,668 representative histories (including separate raw/guarded views).

The two Lean theorems certify only the observed49 admitted and4 rejected oldest prefixes against the accepted table. They do not prove graph enumeration, endpoint coverage, canonical rows, finite centres or orbit196 ancestry. No zero-tail graph, original endpoint, compiler, fixture, native or ref action was performed.

The branch part lists and final manifest identify every actual payload. Concatenate JSON array parts in listed order; do not deduplicate or reorder states, histories or path weights.
