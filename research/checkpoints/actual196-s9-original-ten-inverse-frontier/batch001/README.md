# Original ten-column frontier — focused continuation

Status: COMPUTATIONAL_ONLY_UNCOMPILED. P196 remains unresolved. Every fresh inverse row has an explicit Lean equality source in checks/. No Lean process ran for this packet; JavaScript equality or source review does not constitute kernel acceptance.

SNAPSHOT.json is the entire resumable state: 18219 original ten-column rows, 41306 nodes, all 213 original roots, the global append-only queue and cursor, exact terminal classifications, and the focused queue for node 163. Its word is [2,1,10,9,14,1,12,7,18,5]. All 16000 new rows are preserved as ordered nongrowing/growing predecessor lists and as Lean statements. No other-width inverse was called. No additional root closed: the same 89 roots are closed computationally and 124 remain open. The actual89 Lean certificate is separately saved at 72ba7a485e695dc3bdd173587acba8ca9c9b2193, with source-only five-provider alternative 21c57f3b22240ea3a8e720d5851310a62dd5d96b.

## Exact continuation

Recover ORIGINAL_TEN_ENGINE.js.txt from commit b0a04ee6279d0db79f01835acc5327b660086ed6 at research/checkpoints/actual196-s9-original-ten-inverse-frontier/batch000/. This packet's FOCUSED_SCHEDULER.js.txt exports the complete stepFocused function. Load the JSON snapshot and both CommonJS modules; call stepFocused(snapshot, [163], budget, engine). Save the returned snapshot and generate Lean equalities for only its appended rows. The original global engine's step function remains compatible and skips already expanded nodes. Because the focused scheduler appends to the original global queue, queue.length - cursor is no longer the count of pending original10 nodes; inspect node type0 instead.

Rows0–2212 and their Lean sources remain at batch000. Rows2213–2218 are the six exact original10 terminal specializations saved at 874ba99888080a9d1dd3fe9557343b7670d98483, research/checkpoints/actual196-s9-eighty-nine-tenth-exclusions/source-only/data/TERMINAL_SPECIALIZATION_DELTA.json and checks/SixSpecializations.lean.txt. This packet contains rows2219–18218. Do not rerun earlier rows. Pending9 certificates and short adapters remain explicitly pending; no pending source is silently accepted.

The focus queue retains cursor18864 of34283 entries and 17332 seen node IDs. It has made16000 original10 calls. There is no discovered new cyclic closure or claimed universal orbit invariant. Future work should exploit an exact arithmetic obstruction or a different targeted branch rather than treating further bounded growth as progress toward a proof.

Publication is detached during the external branch-retirement hold; no live ref was changed.
