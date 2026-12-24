# Independent audit of stored eighteen-tail scan evidence

**PASS_STORED_EVIDENCE_ONLY. This is not a Lean certificate or a proof of emptiness.**

Reviewer: `/root/boundary_converse`.
The actual audit command was `python3 lean-work/evidence/EighteenLiteralScan/audit_stored_evidence.py`; it exited 0 with zero failed checks.
No trajectory model was imported or executed. No carry normalization, generated output window, original transition, native Lean invocation, or trajectory was recomputed.

## Complete coverage and exact reuse

The gzip was read completely, including its CRC check, and contains one header plus 27,436 trajectory records. All triples `(a,b,t)` in `range 19 × range 19 × range 76` occur once, in the expected lexicographic order. Every initial row is exactly `[a,b] ++ 9^18`.

Exactly 25,992 records have `b != 9` and the new-trajectory origin label. Exactly 1,444 records have `b = 9` and the reuse label. Every reused complete result equals the corresponding prior `(a,t)` record, including every row and every guard field. The audit additionally compares the actual raw JSON object substring with the old record substring byte-for-byte; all 1,444 comparisons pass.

The audit checked 81,252 stored edge records. It verified row lengths and natural entries, phase progression modulo 76, both recorded carry-bit ranges, all four guard-field names and Boolean values, complete stored target words, and continuity from each saved output window's original crop to the next saved row. This is structural checking of saved data, not regeneration of output windows or carries.

For each rejected trace, `failed_edge = accepted_steps`, its length is `accepted_steps + 1`, all preceding stored checks are true, and the final stored checks contain a failure. Every accepted-step histogram entry matches the summary. There are no stored 228-edge survivors and no claimed returning endpoints among rejected records.

## Maximum and failure indexing

The maximum stored number of accepted edges is 22, attained only by `(a,b,t) = (2,18,23)`. Its failure is at zero-based edge index 22, the 23rd attempted edge, with literal phase 45. The stored final prefix guard and whole-window check are both false. The first stored output coefficient is 9 while the corresponding expected coefficient is 16. These are observations about the preserved trace, not a newly computed trajectory.

## Whole-byte identities

| Artifact | Bytes | SHA256 |
| --- | ---: | --- |
| trajectories.jsonl.gz | 1088891 | `6edefa2c4ba1468bb476e21068ddb1cdc6c330e962dd56588d99cd7079d9025a` |
| summary.json | 3468 | `61fd614bb70fcb6c33e651956ab35875f5412272a1a7d2bd6357b81cbe4ad81d` |
| explore_two_prefix.py | 5603 | `88ab61098640bca08205052b60137bf548f889587ee277b8e8d5ba97d5c7e304` |
| exploratory_results.json | 1372820 | `dc404d919e96d2dc9019e6d815699bec0ddecbb4342808af70b6facf865b1de5` |
| explore.py | 5812 | `ffa6e998afc4ffa49525e167ab36bf1c1e6413b1b285846bd2ac591ffcec8d98` |

The decompressed JSONL has 28,542,372 bytes and SHA256
`23185b8ae06d004d9c5ed6eab5bba132ce059bb7e69317c672f638e0b7f866ad`.
The gzip is 1,088,891 bytes with SHA256
`6edefa2c4ba1468bb476e21068ddb1cdc6c330e962dd56588d99cd7079d9025a`.
Both identities match the recorded summary. The summary and header agree on all shared metadata. Both scan-script hashes, the prior result hash, all nine original Lean-source bindings, and both paired eighteen-tail source hashes match the actual saved bytes.

## Original-guard specification review

Read-only source comparison covered `digits`, `exitCarry`, `window`, `frameWindow`, `Accept`, `PeriodicCapGluing.leftFrame`, `leftCarry`, `leftFrameAt`, and the original `NonSaturation.nextFree/checkEdge/follows` definitions. The saved original scan code uses the same full word `P ++ [9,9]`, actual low carry, complementary reverse inlet, original high-prefix branch, original target-left crop, and complete target equality including both neutral suffix coefficients and the original-length target-right nines.

The scan's `low_guard = True` is justified by the original LEFT-frame constructor, which explicitly sets both suffix guards to true. It does not omit an original prefix guard: the selected prefix Boolean remains checked. The low-head and high-right synthetic entries match the LEFT-frame construction, and Python's `max(1-c,0)` matches Nat subtraction. The 76 literal frames were parsed as static data from the pinned Lean table and matched the stored frame list exactly.

For stored consistency, each high-guard flag was checked against its pinned frame and saved reverse exit, each boundedness flag against the saved source row, and each whole-window flag against the two saved full lists. The audit did not recompute the reverse exit or the output list. The two-prefix wrapper calls the unchanged original exploratory model only for `b != 9`, reuses the original complete result for `b = 9`, and retains the full 228-edge horizon.

This source review does not establish a formal equivalence theorem between Python and Lean. Successful strict Lean compilation, kernel replay, and the imported-axiom audit of the actual certificate remain necessary. The scan status remains computational.
