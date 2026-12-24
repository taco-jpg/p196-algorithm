# Archived Lean: scope and reproducible verification

The active build and the historical source archive are separate verification scopes.
The repository's ordinary verifier includes every module under `lean/P196/`; it does
not look inside ZIP files. The historical archive is preserved byte for byte.

| Source | Lean source files | Status and scope |
| --- | ---: | --- |
| Active `lean/P196/` | 6,387 | The exact mathematical inputs match a successful full CI run; see [CI evidence](lean_ci_verification.json) and [input manifest](lean_input_manifest.json). |
| [`calculation/math_v7.zip`](../../calculation/math_v7.zip) | 34,867 | Historical width-7/8 prefix certificates, outside the active registry and CI. Their archive README reports successful offline builds in October 2026. That historical claim is distinct from a fresh audit. |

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

## Rebuild without mixing archived and active sources

Use [`tools/verify_archive.py`](../../tools/verify_archive.py). It corrects the
archive's old extraction instructions: the ZIP includes a leading `math_v7/`
directory, so simply extracting it at the repository root does not install modules
at `lean/P196/`.

First prepare an isolated project outside the checkout:

```bash
python3 tools/verify_archive.py --work-dir /tmp/p196-math-v7-audit --prepare-only
```

Preparation reads every archived Lean source, preserves its bytes, resolves the
complete active-source import closure, and constructs a temporary registry covering
all archived modules and their published final endpoints. It writes an
`archive-preparation.json` manifest. Preparation is not compilation or verification.

On a machine with enough memory, run the actual build and trust audit:

```bash
python3 tools/verify_archive.py --work-dir /tmp/p196-math-v7-audit --resume --memory-gib 16 --threads 1
```

This invokes the normal verifier in the isolated project: every source is checked
for forbidden proof shortcuts, every module is a build target, every built module
is covered by kernel replay, and final endpoints receive the exact axiom whitelist
audit. The result is recorded in the work directory's `verification.json`. A failed
or incomplete run remains failed or incomplete in that report. `--resume` checks
that the archive, exact staged module set, source bytes, registry, build configuration,
verifier and active dependencies have not changed before reusing build and replay
caches. A stage created before those configuration fingerprints were introduced
must be prepared again in a fresh directory.

The archive imports these active APIs directly; the runner also includes their
16-module transitive import closure:

- `P196.Agent117P2641.Agent124CodeCert`
- `P196.Agent117P2641.Agent124ShortSplit`
- `P196.Agent117P2641.Agent124PrefixL`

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

The separate [archive workflow](../../.github/workflows/verify-archives.yml) uses
standard public Ubuntu runners. It is triggered by changes to the archive,
verification tools, workflow, pinned configuration or the exact active dependency
files, and can also be dispatched manually. Unrelated documentation or Lean research
changes do not start the archive matrix.

The pilot is `K8C010`: its 2,589 archived modules include the historically measured
8.98 GB case. This tests a documented high-memory package before the remaining
matrix work starts. Every job uses a 16 GiB per-process address-space limit, one
Lean worker, one checker worker and one module per kernel-replay invocation.
The pilot's compiled objects and accepted replay fingerprints are available to its
matrix entry under the same immutable input cache prefix; it does not need to
repeat successful heavy work when that cache is restored.

The matrix covers all 31 packages with at most four simultaneous jobs. Every source
assigned to a package is registered and built, including a source not imported by
its final theorem. The runner rejects cross-package imports and checks the complete
active dependency closure. Published final endpoints must be declared in that
package's own namespace. Partitioning does not change theorem source or omit the
ordinary full verifier's compilation, kernel replay or exact axiom checks.

Plan the current input set without claiming verification:

```bash
python3 tools/verify_archive.py --plan-json /tmp/p196-archive-plan.json
```

Prepare and verify one complete package:

```bash
python3 tools/verify_archive.py --package K8C010 --work-dir /tmp/p196-k8c010 --prepare-only
KERNEL_REPLAY_BATCH_SIZE=1 python3 tools/verify_archive.py --package K8C010 --work-dir /tmp/p196-k8c010 --resume --memory-gib 16 --threads 1 --timeout-seconds 19200
```

The input fingerprint includes the archive bytes, selected sources, active
dependencies, registry, pinned toolchain/build files, verifier, lexical helper and
archive controller. Only generated `.lake` progress is cached. A new attempt first
removes its old verification report and writes an incomplete receipt; a failed
process cannot reuse a prior successful receipt. Logs and reports are retained
separately from caches, including failure and timeout outcomes. Receipts record
elapsed time, maximum child resident memory and disk use; the resident-memory
measurement is not an aggregate simultaneous-process peak.

The final job rechecks each package's input fingerprint and complete report. It
requires full mode, a successful process, every selected source/build target,
every accepted kernel key and the exact endpoint/allowed-axiom sets. Missing,
duplicate, changed-only, source-only, failed or incomplete shards fail aggregation.
The union must match all 34,867 current archived source members, with their exact
hashes. Reproduce aggregation after placing each package's `receipt.json` and
`verification.json` together in separate subdirectories:

```bash
python3 tools/verify_archive.py --aggregate /tmp/p196-archive-receipts --report-json /tmp/p196-archive-complete.json
```

A prepared workflow or a started pilot is not a successful archive verification.
Only a passing complete-coverage report upgrades this archive's current build
status. The recorded source-only audit remains accurately labeled until such a
receipt exists. The separate old-tag files documented as needing 20–40 GB are
outside `math_v7.zip` and outside this workflow; this gate makes no claim to compile
them. The repository-wide cache quota is shared with active builds, so cache
availability is an optimization, not a condition for accepting unverified work.
