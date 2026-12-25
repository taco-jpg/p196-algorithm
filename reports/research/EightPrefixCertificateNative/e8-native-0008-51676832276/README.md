# Native8 accepted result checkpoint

Actual run: 51676832276, job 159742335575, attempt 1. Workflow/public source commit: fbd1e03fdad844e29ccdc5f978cf1bbca7ab2c12.

The original batch passed 34 new modules, 34 endpoints, 102 strict-build/replay/imported-audit stages. Existing 282 accepted source/object pairs were reused. Root's separate unchanged metadata intake restored 316 pairs with zero proof, checker, or graph-query invocations; its complete original metadata is under `accepted316/`.

## Exact scope

- 32 further D2 source intervals cover 8000 indices. Prior accepted coverage was 9088; cumulative coverage is 17088/219488.
- Two conditional D3 source intervals are [64,320) plus [78708,78964). Together with prior [0,64), this gives 576/78964 indices, retaining `hI : D2Inverse`.
- Complete D2/D3 source ranges, `HeadRigid7`, P196 remain open obligations.

## Original evidence

`gate/` contains the untouched original master, original 1142-entry gate manifest, direct stage records, logs, source plan, helper records, each of the 34 new source/object pairs. Inherited 282 input pairs remain referenced through their original accepted bindings; they are omitted from this loose copy. The complete original native packet remains byte-identical, represented by two opaque parts under `result_packet/native_result.parts/`. Concatenate PARTS.json order into a fresh file, then verify 7771755 bytes with SHA256 `76f4d8dc145d000e4561946b258f562bacffdf5537b2fd8563d4df4ffce265a4` before opening it. No ZIP repackaging occurred.

The source bundle is the original `bbd115e872a7a995b03e450bc2b8b9eaf0d57ad006edc74eb51f9eefc9ddd954` object. Original native source delta, native context, activation, source-freeze receipts, publication receipts, recovery records remain retained. Historical pending labels belong to their original observation time; they were not rewritten.

The full independent detailed audit is retained verbatim under `reviews/periodic_gluing_actual_result_audit.json`, SHA256 `9dbf09e2b8aeec7ea797ff64773591bba52329ef0fa40e817e944aeea723e20f`. Its compact companion has a separate identity. Recovery inspection SHA256 is `07e3fb2224a30af060cd251a7c67a8572047db052f705289960248bda4ec2abf`.

Original GitHub output artifact 17805870790 is 63226920 bytes, SHA256 `6d701231411cfc7e529f13d44664ab63d28feb0902c5d869ff593db313eac1dc`. Upload receipt artifact 17805022991 is 361 bytes, SHA256 `43f6f9b4d757880337d05c64b113f62c0f6faf726a9e430b899cdecccbc2b6c7`. Public metadata excludes private materialization URLs.

`FILES.json` inventories this publication payload. `SHA256SUMS` covers its payload plus FILES.json, excluding only itself. Repository catalog/changed-only validation is a separate publication-maintenance result, not a proof rerun.

## Exact external-parent boundary

The compact original packet retains the complete original gate manifest entries unchanged. Its original packer explicitly omits 564 inherited parent members (145854480 bytes); restoration requires the exact external 282-pair parent intake. Current target evidence, failures, original source provenance remain retained. The earlier wording about manifest members is preserved only as superseded publication metadata in `publication_preparation/pre_scope_clarification/`. Original proof/transport bytes were not changed.
