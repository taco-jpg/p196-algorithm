# P196 checkpoint22

P196 remains unresolved. This checkpoint concerns the original eight-cell periodic-band right-cap model with a positive return period `304*k`. The decimal196 orbit has not been connected to this model.

## Newly verified mathematics

- A returned full root or cap cannot end in `[3,1,4]`. The preceding coefficient is first forced into the range0…4; the actual opening windows exclude every such predecessor. [Lean source](verified/closing11/EightBulkClosingThreeTail.lean).
- A root ending `[a,15,9,0,1,1,4]` forces `a=2` or `a=11`. The actual rows at phases1,3,5 end in `[8,5,10,1,2,5]`, `[9,2,3,7,5]`, `[15,11,11,6]`, with respective prefix carries0,1,1. This necessary restriction is not yet the complete fifteen-tail exclusion. [Lean source](verified/hosted16/EightBulkFifteenPredecessors.lean).

Both use strict Lean4.19 compilation, official replay of the exact compiled object, 和 imported endpoint axiom checks. There are105 distinct post-v13 mathematical modules,254 audited endpoint symbols, 和269 durable source/object pairs. These totals include older foundations; they are not269 new theorems. The exact deduplicated pair list is [ACCEPTED_PAIR_REGISTRY.json](ACCEPTED_PAIR_REGISTRY.json).

## Verification outcomes retained accurately

Closing11 passed all three proof stages, then failed the final storage-reserve check. Its original failed receipt 和 empty completed-target list remain unchanged. A separate data-only completion rechecked every outstanding file condition without rerunning a proof. The separately accepted pair is recorded in [CLOSING11_ROOT_SEPARATE_ACCEPTANCE.json](verification/closing11/CLOSING11_ROOT_SEPARATE_ACCEPTANCE.json).

Hosted16 completed exactly one module with two endpoints. The following FifteenTail source failed on definitionally equal row aliases. Six explicit `change` insertions have passed source review; their fresh strict run remains pending. The failed source, all logs, 和 the26 blocked targets are preserved. [HOSTED16_ROOT_ACCEPTANCE.json](verification/hosted16/HOSTED16_ROOT_ACCEPTANCE.json) records the accepted prefix.

## Current mathematical work

The remaining Closing batch contains8 modules/24 endpoints over259 reused pairs. The remaining symbolic batch contains27 modules/71 endpoints over258 reused pairs. [PENDING_SYMBOLIC_SOURCES.json](PENDING_SYMBOLIC_SOURCES.json) gives their exact source pins 和 the separate source-only queue. No source-only draft is counted as verified.

The two-nine route now retains the actual prefix carry constraints 和 closing equation. Its adjacent boundary cancellation does not supply strict descent. Candidate suffix deletions are being tested against the already verified alternating-charge invariant; no whole-period peel or arbitrary-cap exclusion is claimed.

## Recovery 和 provenance

[CURRENT_CHECKPOINT.json](CURRENT_CHECKPOINT.json) is the current compact state. The complete previous ledger 和 catalog are preserved under `history/checkpoint21/`; historical status text there is not the current state. The checkpoint commit also retains the immutable Hosted16 report as an additional parent.

Recovery requires Library base18 plus Recovery19 version3 和 the new incremental checkpoint22. Exact original Hosted15 和 Hosted16 workflow artifacts also have independent saved Library copies. Accepted source/object pairs are reused without compilation. Closing09/10 preflight failures, original11 storage failure, width7 closed-unknown, native2315 unobserved, 和 M8 unknown/-9 remain preserved. No old scalar census or unknown query is restarted.
