# Archived Lean: scope and reproducible verification

The active build and the historical source archive are separate verification scopes.
The repository's ordinary verifier includes every module under `lean/P196/`; it does
not look inside ZIP files. The historical archive is preserved byte for byte.

| Source | Lean source files | Status and scope |
| --- | ---: | --- |
| Historical active `lean/P196/` at `e879d8e8` | 6,905 | Complete exact-source coverage of that historical snapshot combines the successful full 755 base and exact original changed-source gates. Earlier accepted scopes, original e891 failures and recovery remain preserved. See the [retained snapshot verification](../VERIFICATION.md#retained-acceptance-of-research-snapshot-e879d8e8). Current migrated-source acceptance remains a separate exact-input requirement. |
| [`calculation/prefixes/offline-releases/math_v7.zip`](../../calculation/prefixes/offline-releases/math_v7.zip) | 34,867 | Historical width-7/8 prefix certificates, outside the active-project registry and build. Their archive README reports successful offline builds in October 2026. That historical claim is distinct from a fresh audit. |

The archive contains 19 width-7 packages (5,711 modules) and 12 width-8 packages
(29,156 modules). Every archived Lean file has different bytes: there are no exact
duplicates within the archive and no byte-identical matches to active Lean sources.
The archive's mathematical conclusions concern the listed prefix exclusions; they
do not establish that 196, or another decimal seed, is Lychrel.

The organization audit checked all 34,867 archived modules and their 16 transitive
active dependencies: no forbidden source constructs, exact duplicates, missing
certificate roots, or unresolved `P196` imports were found. The
[source-only report](../audit/archived_source_rules.json) explicitly records that compilation,
kernel replay and endpoint axiom audits were not run for the archive. Reproduce
that inexpensive source audit without extracting tens of thousands of files:

```bash
python3 tools/verify_archive.py --audit-only --report-json /tmp/p196-archive-source-rules.json
```

## Current package receipts and recovery

**Current accepted scope: 17 packages, 5,053 unique archived modules and 34 final endpoints.** The [accepted aggregate](../audit/collected/archive_continuation_51571092675/accepted-17-aggregate.json) and [independent validation](../audit/collected/archive_continuation_51571092675/accepted-17-validation.json) bind these successful receipts to the original `f0226331` archive contract. The unchanged canonical aggregator checked the collected evidence without rerunning Lean. The full 31-package/34,867-module/62-endpoint requirement remains incomplete: 14 packages still lack accepted coverage. Later successful receipts do not erase earlier failed attempts.

**Historical ten-package observation, retained:**

Ten width-7 packages have artifact-validated successful receipts covering 2,110 unique archived modules and 20 final endpoints. Independently validated K7C004 adds 329 archived modules and two endpoints in [the accepted partial aggregate](../audit/collected/archive_continuation_51571092675/accepted-10-aggregate.json); the earlier nine-package observation is retained. K7C003's later serial 16 GiB run passed all original canonical gates for 649 archive modules plus 16 dependencies, with 665 fresh replays and two endpoints. [The independent collector validation](../audit/collected/archive_K7C003_serial_51557017437/validation.json) preserves exact source/report/artifact identity and the restored 4,742 progress-file transport; the collector did not rerun Lean. The original K8C010 pilot and earlier K7 failures remain unchanged. K7C003's earlier 16 GiB and 32 GiB attempts both failed before successful replay/endpoint audit; their outcomes are preserved separately.

K7C013, K7C016 and K7C018 are included after their completed independent artifact checks. The [current archive status](../audit/archive_parallel_continuation.json) and [consolidated artifact history](../audit/history/historical_archive_ci_f022_20261224.tar.gz) retain exact receipt validation and failed attempts. The [current continuation guide](VERIFICATION.md#current-continuation-and-failed-build-recovery) preserves measured resource evidence and historical launch status. Complete archive acceptance still requires all 31 matching successful package receipts. These partial results do not upgrade the whole archive or the separate active candidate.

## Canonical verification workflow

The maintained commands, manifest, resource limits and automated full audit are
in the [canonical archive guide](VERIFICATION.md). Both CLI entry points
now delegate preparation to `tools/verify_archive.py`; there is no second archive
extraction or registry implementation. The current contract registers all 62 final
theorem declarations, retaining the 31 historical printed endpoints as provenance.

The independent [expanded preflight](../audit/history/archive-verification/preflight-2026-12-23.json) checked
41,254 modules in 470 groups: the archive plus the complete active project. Its
counts and original helper/verifier fingerprints remain intact. This page's
34,883-module source audit has a narrower scope; neither receipt claims archive
compilation, kernel replay or endpoint axiom auditing.

The three direct active imports have a 16-module transitive closure:

- [Agent124CodeCert](../../lean/P196/Prefixes/Framework/EncodedRankCertificate.lean)
- [Agent124ShortSplit](../../lean/P196/Prefixes/Framework/ShortWordPartition.lean)
- [Agent124PrefixL](../../lean/P196/Prefixes/Framework/DigitListAncestry.lean)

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

The [canonical operator guide](VERIFICATION.md) describes the sole
[archive workflow](../../.github/workflows/verify-archives.yml): a high-memory
`K8C010` pilot, the complete 31-package matrix, resumable exact-input caches and
independent receipt aggregation. The guide contains the preparation, verification
and aggregation commands, observed-resource evidence and failure semantics.

The canonical registry covers all **62 final theorem declarations**, including
ancestry statements omitted from the original 31 printed axiom lists. Every
archived source belongs to a complete package, including files outside its final
module's import closure. Full coverage requires all 34,867 exact source members,
all final endpoints, successful full verification reports and matching current
completion logs. The [archive CI tooling receipt](../audit/archive_ci_tooling.json) records
the earlier package-selection regressions and pinned-Lake serialization probe;
it is software-validation evidence, not an archived proof receipt.

A prepared workflow or started pilot is not successful archive verification.
Only a passing complete-coverage report upgrades this archive's current build
status. Both historical source-only receipts retain their original scope and
fingerprints. Separate old-tag files documented as needing 20–40 GB are outside
`math_v7.zip` and outside this workflow; this gate makes no claim to compile them.

The [later collection record](../audit/history/archive-verification/archive_receipt_collection.json) preserves the successful receipt-collection workflow and its unsuccessful complete aggregation: 22 packages still lack accepted coverage. The [canonical guide](VERIFICATION.md#collected-package-receipts-and-serial-continuation) links the guarded serial controller, exact retry limits and reservation rules. Queued jobs and restored caches are not additional accepted proofs.
