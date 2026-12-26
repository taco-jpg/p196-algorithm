> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine24-same-tail-20261224/CHECKPOINT.md). The [preserved original](CHECKPOINT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Serotine24: exact limits of the prefix projection

P196 remains unresolved. This is an excluded research checkpoint; no active module or verifier policy is changed.

## Actual mathematical work

`EightBulkSuffixProjectionAmbiguity` proves that the tails `[18*c,a,4,10]` and `[18*c,0,0,0]` have the SAME original reverse carry c and identical displayed normalization, for either binary c, either common binary terminal inlet b, and every a<=18. Their complete terminal triples differ.

`EightBulkSuffixStateAmbiguity` strengthens this to every bounded displayed FREE-row prefix P and every hidden width m+4. Two bounded rows have equal exact total width and the SAME original `EightBulkFiniteCertificate.Vertex`, but opposite complete terminal-suffix predicates. `terminal_suffix_not_recognizable_from_vertex` rules out recognition of this suffix from a single state over that precise class. The fixed eight-band word is separate. Neither witness is asserted to satisfy Accept, an Edge, domain membership, or a returning cap.

`EightBulkFullWidthBorderCounterexample` gives original Step14 `[6,11] -> [6,8]` with actual highIn0, full equal width10, bounded source, and both original Boolean guards. The complete window ends in6, whereas the original frame requires border5. `no_complete_target` proves that Accept fails for EVERY target. The guard conjunction is a separately exported endpoint.

These results answer the scope question in issue481/8041721365. They do not exclude longer-history refinements. Existing candidateSuccessors completeness, full-word suffix exclusions, and Crop159Coherence remain unchanged.

## Verification boundary

All three sources passed strict Lean4.19.0 compilation:13+11+8 printed endpoints, with only propext/Quot.sound where axioms occur. Exact original compiler receipts and source snapshots are retained.

The first module also passed official SAME-object lean4checker replay, source daa878af/object76d5bdbb. Two imported-audit attempts exited -9 with empty logs; both remain rejected and preserved. A single-symbol audit is in progress. Remaining replay/imported-audit stages are pending; no complete target acceptance or full repository verify.py claim is made.

All94 original repository dependency pairs match their historical accepted source/object/import records. This is exact reuse, not94 fresh replays. A later failed containing batch is distinguished from its individually passed targets.

## Continuing work

`EightBulkCompleteWidthBridge` also passed strict Lean4.19 compilation:3 endpoints in61.872 seconds, source2aacc33c/objectf523aa7a, using only propext/Quot.sound. Against original Geometry, equal source/target lengths reconstruct complete Accept from the exact prefix equation and final coefficient, retaining source bounds and BOTH original Boolean guards. Official same-object replay and imported audit remain pending. Resume only missing verification stages, using successful source/object receipts unchanged.

Central claim: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8042072050
Original question: https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8041721365
Original suffix sources:8caf256ddd34fde8278008f51763c7289e9607c3.
Original prefix/Vertex import bindings: evidence/evidence/dependencies.json.

New sources remain excluded from the active verified tree. No conjecture verdict, complete physical return, or exhaustive semantic audit of the repository is claimed.

## Snapshot storage

Every saved Lean source, including failed and audit snapshots, uses `.lean.txt` to keep this checkpoint outside active source discovery. Restore the `.lean` suffix only inside an isolated reproduction directory before compilation. Historical commands and original dependency paths in receipts remain unchanged. `new-target-objects.zip` preserves all four exact new objects; `OBJECTS.json` binds their source/object hashes without claiming a completed verification gate.
