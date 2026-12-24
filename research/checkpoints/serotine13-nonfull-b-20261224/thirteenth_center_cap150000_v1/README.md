# Thirteenth original-clock continuation: second capped frontier

Status: NUMERICAL_ONLY_PENDING_LEAN. Physical closure: false. P196 remains unresolved.

The single authorized continuation resumed checkpoint 7368b55f32a1cf4f734e42b75fdb797f753ff62d at exact physical node 30,924, child 9, retaining all completed transitions 和 augmented cursors. Limits: 150,000 total physical states; 750,000 total augmented states; 30 additional algorithm seconds. Actual algorithm time: 11.647682 seconds. Full process including serialization: 36.579408 seconds. Exit: 0.

The physical cap was reached at 150,000 states 和 235,171 edges. Completed physical nodes: 86,045. Queued physical nodes: 63,954. Node 86,045 is interrupted before child 35, whose full pending child list is preserved. Augmented states: 541,907. Augmented transitions: 749,758. One augmented update remains queued. The same four closing nodes remain; qualifying controls reached before the cap: zero. The remaining frontier prevents an exclusion claim.

Original clock: `[0,1,0,0,1,0,0,0,1,1,0,0,0]`. Ordinary target: `[11,11] ++ replicate m 0`, `m >= 12`. Source centre: `some (2*d)`. Exact flush target: `[11,11]`, final centre zero. Source normalized residue condition: `(r+d) % 11 = 0`.

Repeated completed thirteen-port transitions: zero. Recomputed completed twelve-port transitions: zero. Fresh twelve-port component queries: zero. Original first-four prefix queries rerun: zero. Native Lean/checker processes: zero. The continuation reused 1,047,299 completed twelve-port suffix requests.

The added Lean theorem `qualifies_original_center_complete` supplies completeness of the original-centre predicate. Its executable definitions are unchanged from original run specification 9eb1ef00. Source v2 a34f0bf8 和 the single full-type/axiom audit received an independent source review; native verification remains pending. This theorem contains no finite-graph closure assertion.

All arrays, interrupted child cursor, parent paths, centre records, augmented cursors, pending frontiers, source scripts, commands, logs, source review 和 initial saved-closing profiles are preserved. Concatenate snapshot.part000 through snapshot.part016; the 3,252,738-byte gzip archive has SHA-256 ae4a5097b8a9ac901245ba2a3edeaa2631362b0c6a49460cbe66da12a3311228. SNAPSHOT_MANIFEST.json binds each archived file. Source prerequisites remain pinned to the immutable parent checkpoint; accepted proofs were reused without native reruns.
