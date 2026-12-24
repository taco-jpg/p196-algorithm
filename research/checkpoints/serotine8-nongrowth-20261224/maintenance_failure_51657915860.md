# Original metadata-audit failure, run51657915860

This is the exact excerpt from the original failed run. Paths in the log describe that historical snapshot. The originally saved plain-text bytes remain in [immutable source a0b98eb8](https://github.com/taco-jpg/p196-algorithm/blob/a0b98eb8756b26fbbeca72ea0b399f7baba8048a/research/checkpoints/serotine8-nongrowth-20261224/maintenance_failure_51657915860.log.txt).

The historical publication manifest named below is preserved in the original accepted19 archive as `evidence/publication_manifest.json`. Its immutable source is [the original publication metadata](https://github.com/taco-jpg/p196-algorithm/blob/b0eb9317bad27bc4736e7201840eb21cb7fd3e7d/reports/research/Direct196NongrowthOverflow/publication_manifest.json). The extracted current-tree copy was removed only after byte-exact archival preservation. The seven errors below are historical evidence, not current navigation links.

```text
2026-12-24T20:05:30.7906661Z {"endpoint_count": 47, "gate12_blob": "f7a99f802ab47594d1bb6b7e5929c7ff734e2fed", "head": "f6b306e05845f9c11e7d9f2b753f02805077d9bd", "new_verification_claimed": false, "owned_file_count": 90, "parents": ["9b6afd2240fb235bf9ff966bdb6578127f187ee2", "e537f8d2bb153064f43c0faf3915237175af6c81"], "proof_source": "fea924c1e4c18b2624da0656472c3d37a2c3dff3", "remote_publication_performed": false, "source_count": 20, "status": "tree_reconciled_pending_existing_gates"}
2026-12-24T20:06:23.3142247Z Manifests: 111; file records: 2402; failures: 7
2026-12-24T20:06:23.3148071Z reports/research/Direct196NongrowthOverflow/publication_manifest.json: digest-mismatch: lean/registry.d/Direct196NongrowthOverflow.json
2026-12-24T20:06:23.3149874Z reports/research/Direct196NongrowthOverflow/publication_manifest.json: digest-mismatch: reports/research/Direct196NongrowthOverflow/source_manifest.json
2026-12-24T20:06:23.3152030Z reports/research/Direct196NongrowthOverflow/publication_manifest.json: digest-mismatch: ../../../.github/workflows/research-serotine8-nongrowth-overflow.yml
2026-12-24T20:06:23.3154188Z reports/research/Direct196NongrowthOverflow/source_history/accepted_gate_08/publication_manifest.json: digest-mismatch: lean/registry.d/Direct196NongrowthOverflow.json
2026-12-24T20:06:23.3156270Z reports/research/Direct196NongrowthOverflow/source_history/accepted_gate_08/publication_manifest.json: digest-mismatch: reports/research/Direct196NongrowthOverflow/source_manifest.json
2026-12-24T20:06:23.3158485Z reports/research/Direct196NongrowthOverflow/source_history/accepted_gate_08/publication_manifest.json: missing: ../../../.github/workflows/research-serotine8-nongrowth-overflow.yml
2026-12-24T20:06:23.3160760Z reports/research/Direct196NongrowthOverflow/source_history/accepted_gate_08/publication_manifest.json: missing: ../../../research/checkpoints/serotine8-nongrowth-20261224/tools/export_dependency_objects.py
2026-12-24T20:06:30.2918226Z Cache saved with key: lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-fea924c1e4c18b2624da0656472c3d37a2c3dff3-51657915860-1

```

The metadata repair is documented in [metadata_disposition_51657915860.md](metadata_disposition_51657915860.md). Subsequent run51659484396 passed the unchanged20-module gate and exact owned-file reconciliation, then rejected four literal paths in the plain-text rendering of this historical excerpt. This Markdown rendering preserves the original excerpt verbatim and identifies its immutable provenance. No checker, proof, source pin, or historical diagnostic was altered.
