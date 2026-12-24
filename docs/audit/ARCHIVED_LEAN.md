# Archived Lean: scope and reproducible verification

The active build and the historical source archive are separate verification scopes.
The repository's ordinary verifier includes every module under `lean/P196/`; it does
not look inside ZIP files. The historical archive is preserved byte for byte.

**Current receipt status:** the [later validated collection](archive_collection_17.json) covers 17 of 31 packages, 5,053 archived modules 和 34 final endpoints; complete aggregation still fails for the 14 missing or unverified packages. The table below preserves the earlier 6,458-module active-source checkpoint. See the [current active evidence](../VERIFICATION.md) 和 [current archive guide](../ARCHIVE_VERIFICATION.md) for the latest completed scopes.

| Source | Lean source files | Status and scope |
| --- | ---: | --- |
| Active `lean/P196/` | 6,458 | Full baseline: 6,387 modules. Thirteen unique changed-source extensions cover 71 additions; the earlier Tail revision retains its affected-closure receipt. The latest assembly/pairing run covers five additions and 43 endpoints with five accepted unchanged keys. See [current evidence](../VERIFICATION.md). The [original manifest](lean_input_manifest.json) remains historical. |
| [`calculation/math_v7.zip`](../../calculation/math_v7.zip) | 34,867 | Historical width-7/8 prefix certificates, outside the active-project registry and build. Their archive README reports successful offline builds in October 2026. That historical claim is distinct from a fresh audit. |

The archive contains 19 width-7 packages (5,711 modules) and 12 width-8 packages
(29,156 modules). Every archived Lean file has different bytes: there are no exact
duplicates within the archive and no byte-identical matches to active Lean sources.
The archive's mathematical conclusions concern the listed prefix exclusions; they
do not establish that 196, or another decimal seed, is Lychrel.

The organization audit checked all 34,867 archived modules and their 16 transitive
active dependencies: no forbidden source constructs, exact duplicates, missing
certificate roots, or unresolved `P196` imports were found. The
[source-only report](archived_source_rules.json) explicitly records that compilation,
kernel replay and endpoint axiom audits were not run for the archive. Reproduce
that inexpensive source audit without extracting tens of thousands of files:

```bash
python3 tools/verify_archive.py --audit-only --report-json /tmp/p196-archive-source-rules.json
```

## Canonical verification workflow

The maintained commands, manifest, resource limits and automated full audit are
in the [canonical archive guide](../ARCHIVE_VERIFICATION.md). Both CLI entry points
now delegate preparation to `tools/verify_archive.py`; there is no second archive
extraction or registry implementation. The current contract registers all 62 final
theorem declarations, retaining the 31 historical printed endpoints as provenance.

The independent [expanded preflight](../archive_verification_evidence.json) checked
41,254 modules in 470 groups: the archive plus the complete active project. Its
counts and original helper/verifier fingerprints remain intact. This page's
34,883-module source audit has a narrower scope; neither receipt claims archive
compilation, kernel replay or endpoint axiom auditing.

The three direct active imports have a 16-module transitive closure:

- [Agent124CodeCert](../../lean/P196/Agent117P2641/Agent124CodeCert.lean)
- [Agent124ShortSplit](../../lean/P196/Agent117P2641/Agent124ShortSplit.lean)
- [Agent124PrefixL](../../lean/P196/Agent117P2641/Agent124PrefixL.lean)

## Resource limits and historical claims

The runner defaults to an 8 GiB address-space limit per process. This is a strict
execution bound, not a measurement of peak resident memory. The archive README
reports approximately 8.8–9.0 GB peaks for some width-8 modules and recommends at
least 16 GB free. A higher `--memory-gib` permits historical re-verification on a
suitable machine; it does not make those modules comply with the active repository's
8 GB per-file policy.

This organizational audit ran in a machine with about 9.7 GiB total memory. A full
fresh rebuild of the archive is not claimed by the active CI evidence. Archived
modules must retain their separate status until the isolated audit finishes
successfully; source presence, a preparation manifest, and a finite computation
are insufficient evidence of a checked proof.

The archive's old `grep` axiom recipe is not a reliable whitelist check: a line
containing both an allowed and a forbidden axiom can be discarded as though it were
safe. The new runner uses the normal verifier's parsed axiom lists and checks each
axiom individually. The original ZIP remains available as a historical record.

## Package CI and complete-coverage acceptance

The [canonical operator guide](../ARCHIVE_VERIFICATION.md) describes the sole
[archive workflow](../../.github/workflows/verify-archives.yml): a high-memory
`K8C010` pilot, the complete 31-package matrix, resumable exact-input caches and
independent receipt aggregation. The guide contains the preparation, verification
and aggregation commands, observed-resource evidence and failure semantics.

The canonical registry covers all **62 final theorem declarations**, including
ancestry statements omitted from the original 31 printed axiom lists. Every
archived source belongs to a complete package, including files outside its final
module's import closure. Full coverage requires all 34,867 exact source members,
all final endpoints, successful full verification reports and matching current
completion logs. The [archive CI tooling receipt](archive_ci_tooling.json) records
the earlier package-selection regressions and pinned-Lake serialization probe;
it is software-validation evidence, not an archived proof receipt.

A prepared workflow or started pilot is not successful archive verification.
Only a passing complete-coverage report upgrades this archive's current build
status. Both historical source-only receipts retain their original scope and
fingerprints. Separate old-tag files documented as needing 20–40 GB are outside
`math_v7.zip` and outside this workflow; this gate makes no claim to compile them.
