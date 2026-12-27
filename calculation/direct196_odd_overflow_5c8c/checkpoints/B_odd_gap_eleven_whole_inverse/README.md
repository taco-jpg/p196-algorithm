# Complete finite odd-gap-eleven inverse explorations

P196 is undecided. The full inverse counts below are executed JavaScript computations, not Lean-verified exclusions. The checkpoint contains an executable Lean version of the inverse algorithm and a separate three-theorem ordinary numeric witness; both are uncompiled and outside the verified source tree.

The exact current target is `[11,11] ++ replicate m 0 ++ [11,11,11,0,11,11,11] ++ replicate m 0 ++ [11,11]`, of length2m+11. A source proof attaching this complete word to the original physical gap11 profile is assigned to issue_frontier. The prescribed first five inverse growths are00011. Both possible growths are tested for the sixth row.

|m|Counts after inverse rows1..5|Sixth nongrowing|Sixth growing|
|--:|--|--:|--:|
|5|1,3,8,28,16|4|0|
|7|1,11,25,56,128|32|0|
|9|1,28,149,148,1024|256|0|
|11|1,71,544,420,8192|2048|0|

This corrects the possible overgeneralization of the two earlier failed sixth-preimage words: many other full oldest words do extend. For example seed49939595999330504040190 has widths23,23,24,25,25,25,25,26 and first palindrome12100000012211221000000121 at step7, after current value6600000005560566000000055. The complete ordinary chain and oldest column word are saved. The Lean full3 records exact seven steps, first palindrome and exact decimal-width inequalities; it does not claim orbit196 membership or yet attach the full abstract physical predicate.

Continuing the prescribed growth prefix000110001 eliminates every surviving word at row9 for m5,9,11. The m7 row7..13 counts are22,6,85,44,26,11,0 for growths0,0,1,0,0,0,1. These are finite computations only. The prescribed older growths must be supplied by an applicable history theorem; arbitrary histories are not excluded. No universal odd-m statement follows from four cases.

The m13 calculation completed the first four inverse rows (1,189,2586,1328 words) and hit the20000-word cap in the fifth layer. It is explicitly incomplete. The last complete layer and cap status are preserved. `checkpoint_codec.cjs` loads it and `resumeCompleteParents` can continue from those words without repeating the earlier four layers. A capped partial fifth frontier is not claimed as a complete result.

## Exact storage and recovery

`summary.json` indexes all nine datasets. Large datasets are exact concatenations of16,000-character parts; each assembly binds every part and the complete logical body. Column words are reversibly encoded as A=0 through S=18. Every stage contains all retained complete words and the parent index for each child. A parent inverse-count tuple is `[parentIndex,completeBit,acceptedCount,afterCounts,reason]`: the outer cut is the index in `afterCounts`, its target is the corresponding parent-word entry, and its before-count is1 initially then the previous after-count. This retains the complete recorded carry-frontier size sequence without repeating target columns and indices. All child words were checked by independently computing their full next column word before retention.

The complete JavaScript routines were executed in the available V8 tool runtime. The saved Node wrappers were not run locally because the executor is unavailable. They have no automatic replay on import. The Lean enumerator preserves the same input bounds, two width-parity terminal cases, outer positivity, stable deduplication and backward composition. Its correctness/coverage theorem remains unfinished; definitions alone do not establish an exclusion.

Related source checkpoints: two positive five-row witnesses a053229b24d0f0434270da5a654b2b745f4f0c75, corrected audit selection b3ba5cc585c4518d637dfe1a0d241206400e7f21; root witness peer a84cdfbac7310d54b4eedc1255b203b081bb3d44; two-word finite certificates0292eb861c89ecfe6fe16cb1801d3fd123065e53 and independent peer4c5111834032643c32e850750f1f16d77e726727; their separately scoped semantic bridge dd0013138f9b3a851c7161090cb1bd528eb9d732. None of those two-word obstructions is used as universal coverage here.
