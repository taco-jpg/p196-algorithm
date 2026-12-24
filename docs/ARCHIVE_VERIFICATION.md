# Reproducing the historical Lean archive

The active project and the historical `math_v7.zip` package are different source
universes. The [active verification record](VERIFICATION.md) covers registered
modules on `main`. The archive contains **34,867 additional Lean files**, with
**31 final modules and 62 final theorem endpoints**. Its historical README reports
Lean checks in October 2026, but these are not a current full-build receipt.

The ZIP remains unchanged. Its checksum is
`2518bcfca41540e9280a62b4f01328d1831fb13582f13c2e8569d2cd658aaa50` (SHA-256).
The [member catalog](catalog/archives.csv.gz) records every archived member and its
content hash.

## Completed source preflight

The 2026-12-23 audit prepared the exact archive together with all 6,387 active
modules. All **41,254 source modules in 470 registered groups** passed the
repository's source rules. The archive uses three direct active imports, with a
complete active dependency closure of 16 modules; no project-source import was
missing. The earlier helper's eight regression tests also passed.

The [machine-readable receipt](archive_verification_evidence.json) records the
archive, helper and copied verifier hashes, source-manifest fingerprints and exact
source-rule output. It separately records **compilation, kernel replay and
endpoint axiom auditing as not run**. The successful source preflight does not
establish that the historical certificates compile against the current foundation.

## Consolidated preparation and audit scopes

The [archive-focused source receipt](audit/archived_source_rules.json) separately
covers **34,883 modules**: the archive and its 16 active dependencies. It also
records compilation, kernel replay and endpoint auditing as not run. The expanded
41,254-module receipt above retains the counts and helper hash of the earlier
implementation; it is not silently relabeled as the narrower run.

[verify_archive.py](../tools/verify_archive.py) is now the sole preparation and
full-run implementation. It preserves source bytes, resolves the exact active
closure, copies both `verify.py` and its runtime dependency `lean_source.py`, and
registers all **62 final theorem declarations**. This includes the ancestry
statements omitted from the archive's 31 historical `#print axioms` commands;
those original printed names remain recorded as provenance. Registration for
audit does not establish a theorem.

## Automated package verification and complete coverage

The single [archive workflow](../.github/workflows/verify-archives.yml) runs
independently of the active-project gate. Its [GitHub Actions page](https://github.com/taco-jpg/p196-algorithm/actions/workflows/verify-archives.yml)
shows each attempt. Changes to the archive, verifier and support files, workflow,
pinned configuration or active Lean sources trigger it; **Run workflow** also
starts an attempt. The last accepted active composition covers 6,660 modules at 4caf through the successful full base 和 three exact extensions. The final fb4 Acceptance packet passed its own gate, while the 6,661-module candidate's final composed binding remains pending. This does not verify the separate archive. See [active verification](VERIFICATION.md#current-active-verification).

The archive workflow first produces an immutable package plan. Its pilot is
`K8C010`: 2,589 archived modules, including the historically measured 8.98 GB
case. A successful pilot releases the matrix for all **31 packages**, with at most
four jobs running together. The matrix's `K8C010` entry can reuse the pilot's
matching generated objects and accepted replay keys. It still executes the full
verifier against that package's exact inputs.

Each package registers every source assigned to it, including files not imported
by its final module, together with its exact active dependency closure. The
runner rejects cross-package imports and unexpected namespaces. Across the
matrix, this covers **34,867 archived modules and all 62 final theorem endpoints**;
the union of active dependencies contains 16 modules. Source bytes and the active
registry remain unchanged.

The original canonical workflow jobs use a 16 GiB per-process address-space limit,
request `LEAN_NUM_THREADS=1`, 和 use one kernel-replay worker with one module per
replay invocation. The Lean pool setting is a request, not a process-wide bound on
observed OS threads; later diagnostics measured larger thread counts. The runner's
320-minute timeout sits inside a 350-minute composite step and 360-minute job;
kernel replay stops starting chunks after its own 270-minute budget. Preparation,
cache restoration and evidence preservation also consume the outer job budget.
A timeout, failed compilation or incomplete replay fails the attempt.

The runner captures observed physical memory, available cgroup limits and disk
space in `runner-resources.json`. A 16 GiB address-space limit does not reserve
16 GiB of physical RAM. Actual hosted-runner capacity must be read from that
attempt's evidence; no successful archive build follows from configuring a limit.
The archive README reports approximately 8.8–9.0 GB resident-memory peaks for some
width-eight files and recommends at least 16 GB free. Historical verification
above the active 8 GB contribution budget does not make those files comply with
that budget.

Only generated `.lake` progress is cached, under the package's complete input
fingerprint. Cache availability is optional; the repository-wide quota is shared
with active builds. **Re-run failed jobs** or a new workflow attempt can reuse
matching completed build products and accepted replay keys. Reuse never skips
the exact-source full verification gate, and no completion time is promised.

The `archive-plan` artifact identifies every package and its inputs. The pilot
artifact is `archive-pilot-K8C010`; matrix artifacts are
`archive-package-<package>`. Each package preserves:

- `archive-preparation.json`: exact source, dependency, registry, toolchain,
  build-configuration and verification-tool fingerprints;
- `verification.json`: the normal verifier's full phase report;
- `verification.log`: the current verifier's complete output;
- `receipt.json`: process result, report/log hashes, exact completion-marker
  presence, resource measurements and acceptance errors;
- `runner-resources.json`: observed runner capacity at preparation.

A new invocation removes the preceding report and begins with an incomplete
receipt. A passing package requires exit status zero, an exact
`ALL CHECKS PASSED` log line, and a complete full-mode report covering source
rules, every selected build target, accepted kernel keys and the exact
endpoint/allowed-axiom sets. A successful old report cannot rescue a failed new
process. Cache saving and artifact upload are attempted after failure as well;
an externally terminated runner can interrupt those preservation steps.

The final job independently rechecks each package receipt, input fingerprint,
report and log. Missing, duplicate, changed-only, source-only, failed or incomplete
packages fail aggregation. The verified source union must equal all 34,867 ZIP
members with their exact hashes, and the reports must cover all 62 final
endpoints. Its `archive-aggregate` artifact records that outcome. A queued pilot,
partially compiled cache or passing single package does not establish complete
archive verification. The retained local receipts remain source-preflight-only.

## Prepare, verify and aggregate with the canonical runner

The historical extraction recipe assumes `lean/` lands at the checkout root.
Every member actually begins with `math_v7/`, and the archive has no standalone
Lake project. The canonical runner supplies the corrected layout, registry,
configuration and toolchain in a fresh directory outside this checkout.

Inspect sources or produce the full deterministic package plan without compiling:

```bash
python3 tools/verify_archive.py --audit-only --report-json /tmp/p196-archive-source-rules.json
python3 tools/verify_archive.py --plan-json /tmp/p196-archive-plan.json
```

Prepare and verify a complete package on a suitable machine:

```bash
python3 tools/verify_archive.py --package K8C010 --work-dir /tmp/p196-k8c010 --prepare-only
KERNEL_REPLAY_BATCH_SIZE=1 python3 tools/verify_archive.py --package K8C010 --work-dir /tmp/p196-k8c010 --resume --memory-gib 16 --threads 1 --timeout-seconds 19200
```

Repeat `--package` to select several packages, or omit it to stage the entire
34,883-module universe. The default per-process address-space limit remains
8 GiB; the explicit 16 GiB above is a historical-audit choice. `--resume` validates
the selected sources, current registry policy, build configuration, verifier,
lexical support helper and archive controller before reuse. Changed inputs or
endpoint contracts require fresh preparation. Package splitting does not weaken
compilation, kernel replay or the endpoint checks.

For complete-coverage aggregation, place each package's `receipt.json`,
`verification.json` and `verification.log` together in its own subdirectory:

```bash
python3 tools/verify_archive.py --aggregate /tmp/p196-archive-receipts --report-json /tmp/p196-archive-complete.json
```

The old grep recipe is not a whitelist audit: a line can contain both allowed and
unexpected axioms. The ordinary verifier checks each reported axiom against
`propext`, `Classical.choice` and `Quot.sound`; aggregation checks those exact
reported lists again.

## Compatibility entry point and retained evidence

[prepare_archive_audit.py](../tools/prepare_archive_audit.py) is a compatibility
CLI delegating to the canonical runner. It has no separate extraction, import or
registry implementation and never starts a build:

```bash
python3 tools/prepare_archive_audit.py --plan
python3 tools/prepare_archive_audit.py /tmp/p196-math-v7-audit
```

It now produces `archive-preparation.json`. The older `archive-audit.json`,
`archive-imports.json` and `active-inputs.json` names describe only the completed
expanded preflight; its exact fingerprints remain in the
[historical expanded receipt](archive_verification_evidence.json).

```bash
python3 -B -m unittest discover -s tools -p 'test_verify_archive.py'
python3 -B -m unittest discover -s tools -p 'test_prepare_archive_audit.py'
```

The [archive-focused audit](audit/ARCHIVED_LEAN.md) retains the package counts,
source-check receipt and historical resource context. The [archive history](../ARCHIVE.md)
separately covers old Git tags and failed drafts. This runner handles the identified
`math_v7` format; it does not claim to compile every historical Git revision.

## Current continuation 和 failed-build recovery

Artifact-level review confirms successful receipts for **eight width-7 packages covering 1,132 unique archived modules 和 16 final endpoints**: K7C000, K7C001, K7C002, K7C007, K7C008, K7C013, K7C016 和 K7C018. This is partial archive coverage. The original K8C010 pilot failed during its build, so the completed 31-package aggregate is still unavailable. The [continuation record](audit/archive_parallel_continuation.json) retains the exact plan, workflow identity 和 receipt requirements.

K7C003 also failed under its 16 GiB per-process address-space cap. The preserved diagnostic records an explicit out-of-memory failure, largest sampled virtual size of 15.8546 GiB 和 largest sampled per-process resident size of 2.9610 GiB. Those maxima came from different processes at different samples; neither is a guaranteed instantaneous peak. Low sampled resident usage does not rule out exhausting the virtual-address allowance. The measurements support a controlled retry but do not establish virtual-limit causation, physical RAM exhaustion or a cgroup OOM kill. Its exact cache-save evidence remains preserved. Subsequent exact-key observations found no reusable cache; the source-bound preservation attempt produced metadata only.

The later [32 GiB cold retry](https://github.com/taco-jpg/p196-algorithm/actions/runs/51546968715), [job 159309395679](https://github.com/taco-jpg/p196-algorithm/actions/runs/51546968715/job/159309395679), failed at the build stage after 14 controller tests 和 metadata/preparation checks passed. The retained stdout reports `P196.BatchPrefix4.K7C003Branch` with `INTERNAL PANIC: out of memory`; replay 和 final endpoint audit did not run. The f022633 proof fingerprint 和 preparation bytes are unchanged. This attempt supplies no successful archived compiler receipt. The retained history contains cache-save logs, metadata 和 receipts, not recovered compiled `.lake` progress. The later [cache audit 和 preservation record](audit/archive_parallel_continuation.json) records the absent exact key 和 metadata-only preservation outcome.

Independent source/report validation now accepts K7C013, K7C016 和 K7C018. The earlier K8C010 和 K7 failures remain failed, including the newly inspected K7C012, K7C014 和 K7C015 receipts. Neither a later package success nor a retry erases those outcomes. The [consolidated artifact history](audit/history/historical_archive_ci_f022_20261224.tar.gz) preserves exact receipts, logs 和 source identities.

The [preserved resource measurements](audit/archive_parallel_continuation.json) preserves the K7C003 diagnostic without replacing the earlier continuation report. Its SHA-256 is `dfefbe9a07a74a073551aa68d56a17d19db17a32c6174e43263baabd02300ef6`. Archive proof bytes, endpoint contracts 和 whole-package acceptance remain unchanged. All 31 matching successful receipts, 34,867 source members 和 62 endpoint audits are still required for complete acceptance.

### Historical continuation launch

The following preserved launch record describes the earlier stage when the original pilot was running. Its progress statement is historical.

[Run 51531667591](https://github.com/taco-jpg/p196-algorithm/actions/runs/51531667591)
checks the 30 packages other than K8C010 using the unchanged canonical composite
action, with at most four package jobs running concurrently. The original
K8C010 pilot continues in run 51513534539. The new plan job passed its exact
31-package, 34,867-module, 62-endpoint contract and pilot-fingerprint checks.

The temporary maintenance workflow is pinned to the f022633 source and verifier
contract. Its aggregate downloads the original pilot receipt together with the
30 independent receipts and invokes the existing complete aggregate validator.
A missing, incomplete or mismatched receipt prevents acceptance. The
[continuation record](audit/archive_parallel_continuation.json) identifies the
branch, commit, workflow hash and run. This changes execution scheduling without
changing the proof sources, acceptance rules or mathematical claims.
