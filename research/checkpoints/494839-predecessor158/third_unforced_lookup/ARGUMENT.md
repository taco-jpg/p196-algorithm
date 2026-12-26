# Exact saved-memo classification

One lookup-only invocation classified every 19-cubed initial triple at each of four roots. No transition, recurrence, incoming-image enumeration, feasibility query or Lean invocation occurred.

| Root | Row index | Known dead | Known live | Unknown | Unknown first extras |
|---|---:|---:|---:|---:|---|
| (6,0,0,1) | 134 | 5415 | 0 | 1444 | 3,9,12,18 |
| (6,0,0,10) | 143 | 5776 | 0 | 1083 | 3,12,18 |
| (6,0,5,4) | 156 | 5776 | 0 | 1083 | 0,5,14 |
| (14,1,0,0) | 931 | 6137 | 0 | 722 | 9,18 |

The total is 23104 known negatives and 4332 unknowns. All known negatives reuse one-column projections. For each listed unknown first extra, all 361 second/third extra pairs are unknown. Neither shorter positive projections nor missing entries certify a positive third-column path. The saved unforced third memo has no phase22 entries because the original query forced the same actual c22/c23/c24 before its unforced phase25 continuation.

The additional sound union over all eight saved forced carry codes adds no unconditional classifications. Some codes are negative; other codes are missing. A positive forced third decision would give a partial unforced path, and eight negative codes would close an unforced triple. Neither inference resolves an additional triple here.

All seven retained incoming choices are closed. Their exact preimage IDs are 6,10,14,111, their actual (H21(12),L21(12)) pairs are (1,0),(0,0),(0,1),(1,1), and their respective c22/c23/c24 choices are {(0,1,0),(1,1,0)}, {(1,1,0)}, {(0,0,0),(1,0,0)}, {(0,1,1),(1,1,1)}. The 5869 candidate lookups comprise 1972 old forced-two negatives and 3897 new forced-three negatives, with no missing or positive conditional result. All 21 original context records are retained. Of the 4332 unforced unknown triples, 3453 lie in these retained incoming images and 879 lie outside them. The conditional result does not close every unforced extension.

RESULT_DATA.json preserves every disjoint 19-bit mask, all original context records, conditional choice counts, and the first unknown triple with eight saved-code lookups. Unknown is not a survivor or counterexample. No all-family finite closure has been extracted, and no formal proof status is promoted.

The parent has authorized a separate source-only sparse unforced increment over exactly these 4332 triples. It must import all completed memos, preserve the 23104 projected negatives, omit incoming and forced-code premises from the root contract, and keep width at least15 explicit. No new feasibility invocation belongs to this lookup packet. A positive sparse root would obstruct unconditional closure without refuting the incoming-conditioned exclusion.

The exact source and boundary were remote/read back before this single classifier invocation. EXECUTION.json records 0.616240494 seconds; PROCESS.json records exit0, 0.810468380 seconds, and empty stderr. Source, boundary, data, original stdout/stderr and start/process receipts remain separate.

The inherited two-column source/data peer is 5d040052035f2123ed8e32782cf8697f32f1a4e7, full index f16ec09ec0c7c67c210375bd1d2a8a8b03b540c4. The original third-column source peer is 035ea146a5ef7f661430429e7e48965f25abb288. Independent review of the new third-column saved result remains in the semantic-review lane.
