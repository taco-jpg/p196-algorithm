# Checkpoint 74 recovery

`STATE.json` is the current recovery record. `INDEX.json` maps complete immutable evidence to repository paths and retains all prior records without changing their fields. Its compact JSON representation preserves the exact record values; the original checkpoint73 index remains referenced by identity.

Each new `evidence/<git-blob>.txt` leaf is an existing complete UTF-8 Git blob. A `WHOLE_HOSTED` delivery declaration identifies a previously sealed source or independent-review packet; it is not a claim that a new native verification run passed. Identity-only products and parts-only wholes are not promoted to whole delivery.

Current source: `aa97c29761c0fca68784e790828179a0f30eca73`.
Current CI: `dbba67749c4df793af31b8cc702ffaa2f4f9caa2`.
Selected next proof source: `70e3e663516214c5e01135d13e1a246d228cef2c`.

No original Actions log or archive is reopened by checkpoint recovery. The failed Fresh11 log is closed after one original acquisition; all older exclusions and pending custody barriers remain binding. Runtime restoration uses ordinary immutable Git copies.

The latest descriptor correction distinguishes the whole Lean tree from its P196 child, with all four original records, twelve exact metadata spans, and the full inverse retained. Actual native trees and source text were not changed by that correction.

This checkpoint is an in-progress handoff. The final count proof, origin integration, full Lean/native gates, final reference and reproduction checks, remaining history chronology, main publication, and post-publication inspection are still required.
