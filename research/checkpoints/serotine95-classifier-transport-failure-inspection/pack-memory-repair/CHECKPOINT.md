# Fixed-memory Git inspector preparation

The original second isolated inspector failed before data acquisition: read-only Git call 3 (`diff`) returned 128 with the fixed `memory_or_mapping` classification. Its saved original record is bound in DIAGNOSIS.json. Earlier `rev-parse` and `rev-list` succeeded. The archive failure phase is still unknown.

The helper changes one subprocess argument-list site, adding three command-local settings: `core.packedGitWindowSize=8m`, `core.packedGitLimit=32m`, and `core.deltaBaseCacheLimit=8m`. The exact inverse restores the previous 20816-byte helper. All 18 other declaration blocks, the workflow, all guards, and the existing 256 MiB / 30 CPU-second / 120 wall-second limits are unchanged.

The helper source snapshot is `821bb7c06c3e745df92076aba9e7f042427f77db`. REQUEST and the control-review contract remain unfrozen with no activation base or current root review. Root owns the final review and activation. No inspector, native proof, original-byte validator, or artifact payload action has run in this preparation. Only the fixed 11085-byte failure artifact is eligible for a future isolated acquisition; the original native evidence remains excluded.
