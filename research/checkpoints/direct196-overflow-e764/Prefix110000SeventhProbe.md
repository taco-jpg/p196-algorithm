# Seventh-column predecessor checkpoint: two assigned 110000a roots

After two authorized batches, both roots remain **UNKNOWN_ROW_CAP**. Neither a complete target rank domain nor a cycle has been established. This checkpoint gives no exclusion theorem or actual-orbit conclusion.

Only [11,11,0,0,0,0,a], a∈{0,11}, was queried. The existing no_pred, overflow_tail, and pred definitions were loaded unchanged from the saved FastPred Python port. No old root or census was regenerated. Each invocation allowed 10,000 NEW rows per root; the second restored the exact first-batch cursors without reevaluating saved predecessor lists.

| Root | Total rows | Finished rows | Active DFS rows | Largest finished subrank |
|---|---:|---:|---:|---:|
| [11,11,0,0,0,0,0] | 20,000 | 19,796 | 204 | 21 |
| [11,11,0,0,0,0,11] | 20,000 | 19,795 | 205 | 21 |

The pending previously unqueried words are [10,3,11,3,2,5,16] and [5,1,11,5,11,6,18]. Finished subranks are not target bounds. A saved-row readback checked finished-rank descent and exact stack/child-index consistency, without querying the inverse again.

## Current artifacts

- probe_prefix110000_seventh.py: Git blob e9116543b0ff717e522aa63e8f2d89a94cd26737.
- prefix110000_seventh_probe.json.gz: Git blob 59c246bd4f2696da6a85f7295e7dfff47dfcff8e.
- Raw JSON: 15954866 bytes; SHA256 3537f7d4538d5bcaefd7a296b6c7f994d0a0b2bba30844a71f936a1601c44952.
- Deterministic gzip: 481202 bytes; SHA256 9e97bc2410eb44ac4442fdf6c0f1d23d06f01aad4d4d128d1879a4a3c41c17d3.
- Unchanged inverse-source SHA256: cd530129cf3ac98bb973272775ee71ea32271765ec8451084d305430969a10dd.
- Traversal-source SHA256: 5c74317df47915df701712113616bdaab0469e6505fae629818aa9a96e59b54a.

The checkpoint records its parent SHA256 a08dc718f94a43e7fd425f01590ba233d98ad625e817fa4777381ed7f8f6fa15, prior row counts, and complete prior pending frames. The initial checkpoint remains remotely available as blob7f28c15aa35944b888509bd8c4c3239bbb4cb9c2, with original scriptd3b07c67e23d67b8d0337d8617f2d60a240cdb2c.

Use the existing research/checkpoints/direct196-overflow-e764/ destination. The script accepts explicit paths. A further authorized batch can use --resume and an explicit new-row allowance; matching inverse hash and exact roots are enforced. Every saved row is reused. No third batch has run.

If a finite closure is obtained, all short crossings below width seven still need completion before an actual ancestry theorem follows. If a cycle is found, its saved fixed edges can be checked using the existing Lean walk API. Neither outcome is asserted here. These UNKNOWN rows do not strengthen the sixth-column Lean results.
