# Native source-delta historical reference contexts

Status: source prepared; independent review and actual maintenance validation are pending. No proof, checker, intake, query, branch update, or main publication is performed by this packet.

This extends the existing A85 snapshot-context implementation at commit `b24a3b6212601155bec1676531154847c4b72840`. The helper and nine original tests also have identical Git blobs at the later actually tested A85 runtime4 source `595fa803902c8ec0e421ae39cfc8081d05160b90`. Coordination was posted and read back in Issue481 comment8050129951.

The public `load_contexts(root)` and `historical_target(contexts, archive, candidates)` signatures remain unchanged. The original `historical_target` body, existing generated-output receipt branch, and all nine original tests remain byte-identical. The support hook is exactly A85's original `c437cc7d6ca730bba98e085b9d2b376d06099a4c`, with no other reference-checker edit.

An explicit `native-source-delta-v1` context binds only the three original native6–8 source-delta archives already preserved in the owned publication. The declaration pins each ZIP, original manifest, source commit/tree, base commit, source-plan path, complete `docs/catalog/files.csv`, catalog producer, and the original generated-output set. The adapter checks exact A/M/D path and mode semantics, archive membership, every new Git blob, tracked source identities, and non-generated inventory/member agreement. The original archives, manifests, and inventories are not rewritten.

The manifest's source identity is historical provenance. This helper does not repeat the native packet's Git bundle validation or proof acceptance, and does not claim to verify an out-of-archive file's current bytes. The existing `historical-snapshot-path` status means only that the path occurs in the exact preserved inventory. Current links, unknown paths, unregistered archives, and archive-local heading failures retain their existing behavior. Unknown context kinds fail closed.

The existing dispositions ledger receives nine exact source/target declarations for the 17 observed literal occurrences. Four frozen workflow histories each name one historical branch and one generated runtime path; the native6 wrapper README names its historical branch. Each row resolves to the unchanged preserved declaration, not to a fabricated current runtime or live branch. All 68 prior rows and all other ledger fields remain unchanged.

The new regression source includes rejection cases for unknown kinds, changed ZIP/manifest identities, changed source commit/tree/base/plan, unexpected A/M/D members, modes and Git blobs, absent or altered inventory, tracked-input and catalog-producer mismatches, unknown/current paths, bad archive-local anchors, escaping paths, duplicate contexts, and unregistered native archives. The proposed tests have not yet been executed.

The original catalog/reference failures remain retained. A source-preparation-only attempt also failed while assuming every existing disposition ID ended in a number; its exact partial outputs and source were preserved before using unique `E8-NATIVE-SNAPSHOT-*` identifiers. This was not a reference-audit or proof execution.
