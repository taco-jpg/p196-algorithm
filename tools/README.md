# Repository tools

The [research guide](../docs/RESEARCH_GUIDE.md) explains the mathematics. These tools maintain or verify the recorded evidence. A successful source, reference or preservation check is separate from a Lean proof.

## Canonical maintenance commands

| Tool | Purpose and output |
| --- | --- |
| [research_catalog.py](research_catalog.py) | The single generated research catalog. `--write` updates the existing indexes and `docs/catalog/`; `--check` verifies them against current sources. `--query N228CycleLift` searches the same result and source records. |
| [check_references.py](check_references.py) | The single reference-checking entry point. `--check` checks active references and recorded historical dispositions; its support module supplies the deeper source, archive and citation scan. |
| [audit_checkpoints.py](audit_checkpoints.py) | Checks JSON/JSONL syntax, retained manifest payloads, source identities and consolidated outcome paths. `--verify-generated` additionally runs the existing bounded three-cell witness check. |
| [audit_preservation.py](audit_preservation.py) | Requires every original file, one-to-one move and reviewed content edit to match the [preservation receipt](../docs/PRESERVATION.md). It does not auto-approve changed hashes. |
| [verify.py](verify.py) | The active Lean source rules, Lake build, kernel replay and endpoint axiom audit. Full and changed-only verification have different scopes; see [verification evidence](../docs/VERIFICATION.md). |
| [check_lean_evidence.py](check_lean_evidence.py) | Read-only comparison with the pinned full-CI mathematical-input manifest. Run without arguments. It checks proof-input identity separately from the verifier implementation; it does not execute Lean, and changed proof inputs require fresh verification. |
| [verify_archive.py](verify_archive.py) | Audits or restores the historical math bundle into a separate registered project. `--audit-only` does not extract or compile; `--prepare-only --work-dir PATH` prepares the isolated project. See the [archive verification guide](../docs/archive/LEAN_SOURCES.md) for full verification and its resource limits. |

The current file inventory and the immutable preservation baseline serve different purposes. Keep one current catalog; do not add another independent list of supposedly proved or unformalized results.

## Mathematical computation helpers

| Tool | Exact boundary |
| --- | --- |
| [alert_check.py](alert_check.py) | Two independent ordinary-number engines compare the supported fixed T* `B34/W9/U3` template schema at exactly `t=120` and `t=240`. The implementation rejects other shapes and epoch lengths. A pass is finite differential replay, not an all-width lemma or all-time witness. |
| [parametric_verify_r30.py](parametric_verify_r30.py) | Entry point for the R30 two-parameter decimal-return checker in its existing source package. Its mathematical scope remains that package's documented model. |
| [universal_edge_verifier.py](universal_edge_verifier.py) | Q50's exact one-parameter folded-pairword edge checker with affine normalization and physical guard conditions. Python execution and the underlying paper argument must not be relabeled as a registered Lean theorem. |

Run each helper with its documented input schema and preserve the associated source predicate, parameters and outcome. An abstract, bounded or conditional check cannot fill an unrelated physical-return hypothesis.
