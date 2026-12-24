# Metadata repair after hosted run 51657915860

## Exact current-file repair

The current publication manifest contained three stale generic `files` records. Their SHA256 和 byte counts now match the current registry fragment, current source manifest, 和 current workflow. The top-level `registry_sha256` already matched the current registry; it required no edit. The accompanying patch records every changed byte in the publication manifest. Module declarations, endpoint declarations, source pins, dependency pins, 和 verification input pins were not modified.

| Current repository file | SHA256 | Bytes |
| --- | --- | ---: |
| `lean/registry.d/Direct196NongrowthOverflow.json` | `84e13a450c7a67969e36064ccc6a57841103c4fe63fdcb52c30e835280fd75f4` | 10736 |
| `reports/research/Direct196NongrowthOverflow/source_manifest.json` | `7e7bf7690e02edbcbf61f29d911d3c4e61e5d3c09ec3ee86c1f3d28fa9e75240` | 20682 |
| `.github/workflows/research-serotine8-nongrowth-overflow.yml` | `a1dae8a9c9dd36e9da91d4915ce516f7364006cad8de4fa43b8c5f875236bc4e` | 33960 |

Publication manifest before repair: `ac45696c398284362ac8563502894eb3ae883033ab4b058e4dfa97e70f84a08c` (22059 bytes).

Publication manifest after repair: `99260c5800112d26a114596da0bf5d4419a2485d69fdd5e1a5054e9e1c65c16b` (22059 bytes).

## Historical extracted-copy disposition

The extracted historical publication manifest under `source_history/accepted_gate_08` repeats stale references to mutable current registry/source-manifest files. Its two relative workflow/exporter paths also no longer resolve from that deeper extraction directory. These four historical inventory defects are separate from the three current-file repairs. The historical document must retain its originally emitted bytes; rewriting its hashes to present values would falsify the frozen artifact.

Exact extracted historical document reviewed:

- SHA256: `41a677469eedfa1d24eedf502163e8997a0d81c78fbcf5ae1df2731f02d23eb0`.
- Git blob: `23869a3c58b3200e82859cafd77b7adf2e42be1b`.
- Bytes: 20682.

The coordinator designated the original accepted nineteen-module archive for preservation under `source_history/accepted_gate_08`: archive Git blob `51ff9d8db7d6d43f95c666d451c3d720a9876e2b`, companion manifest Git blob `1cff9c3146f38033e8d4b7e86a34847513458134`. Those archive objects were not available in this local checkout during this review. Removal of the redundant extracted publication copy is justified only with its exact bytes retained as the original archive member `evidence/publication_manifest.json`, matching the historical SHA256 above. This worker did not remove or rewrite that historical copy. The archive preserves the historical metadata, including its defects; it does not convert stale external hashes into current valid claims.

## Verification status

The coordinator reported that hosted run `51657915860`, job `159679743101`, passed twenty source builds, one fresh replay, nineteen accepted reuses, 和 forty-seven endpoint audits, with receipt commit `9b6afd2240fb235bf9ff966bdb6578127f187ee2`. The locally available proof report at review time still recorded the earlier nineteen-module/forty-five-endpoint gate. No compiler, checker, maintenance gate, network request, Git ref change, or publication was executed by this metadata repair. The existing maintenance gates remain mandatory; this checkpoint makes no new Lean verification claim.

## Coordinator completed preservation check

The original Actions ZIP `17796171718` contains `nongrowth-import-closure/evidence/publication_manifest.json`: 20,682 bytes, SHA256 `41a677469eedfa1d24eedf502163e8997a0d81c78fbcf5ae1df2731f02d23eb0`. All 476 closure files were deterministically repacked with the original archive format. The resulting 19,175,356-byte archive has SHA256 `d105e0348bfc16ca1f80677e41da97747dde0c2ffd2c0155e7eb89a8f3235c5c`, exactly the already published archive Git blob `51ff9d8db7d6d43f95c666d451c3d720a9876e2b`. The archived historical publication bytes are therefore preserved exactly, including the stale external hash records. The redundant extracted publication copy is removed; the original archive 和 companion archive manifest are retained under the historical directory. This is archival relocation, without a change to any historical proof receipt.

The workflow's preferred restore key is updated to the actual twenty-module accepted cache from `fea924c1e4c18b2624da0656472c3d37a2c3dff3`, run `51657915860`, attempt 1. No mathematical source, proof scope, checker, resource control, or maintenance gate changes. This avoids redoing the already accepted twentieth module. The current publication file-map records the resulting workflow bytes. The initial three-record repair patch is retained as the earlier repair stage, not misrepresented as the later cache-selection change.

The accompanying actual job-log excerpt preserves the seven original metadata errors 和 successful exact-tree reconciliation. The original accepted twenty-module proof remains at immutable receipt `9b6afd2240fb235bf9ff966bdb6578127f187ee2`. All maintenance checks must pass on the new candidate before main publication.
