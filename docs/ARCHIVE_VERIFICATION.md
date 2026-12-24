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

## Current collected archive evidence

The [latest source-bound collection](audit/archive_collection_17.json) accepts **17 of 31 packages**, covering **5,053 of 34,867 archived Lean modules** 和 **34 of 62 final endpoints**. These totals come from already completed package receipts under the unchanged pinned verification contract. They do not claim complete archive verification.

The receipt-selection job `159474650433` in run `51596565690` completed successfully. At the recorded observation, the overall workflow was still in progress because its separate `K8C004` recovery job remained running; that unfinished attempt contributes no accepted coverage. The canonical aggregate retained **failure** because 14 packages remained missing or unverified 和 the accepted sources did not cover the complete archive. The exact collection artifact, selected package list 和 independent receipt checks are retained in the linked record.

The earlier nine-package collection below remains an immutable historical checkpoint. Its source receipts 和 failed attempts are preserved; the later totals supersede only the current coverage summary.

## Historical nine-package collection and serial continuation

The [source-bound collection record](audit/archive_receipt_collection.json) records **nine passing packages, covering 1,781 of the 34,867 archived modules** under the original pinned `f0226331` verification contract. The passed packages are `K7C000`, `K7C001`, `K7C002`, `K7C003`, `K7C007`, `K7C008`, `K7C013`, `K7C016`, and `K7C018`.

The [receipt collection run](https://github.com/taco-jpg/p196-algorithm/actions/runs/51568891893) passed its scheduling and collection job, including 26 controller regression tests. The unchanged canonical archive aggregator separately returned **failure**, because **22 packages remain missing or unverified** and the verified source union does not cover the ZIP. Its [retained collection artifact](https://github.com/taco-jpg/p196-algorithm/actions/runs/51568891893/artifacts/17761875203) keeps the accepted receipts together with the unsuccessful historical attempts. Workflow success is not a claim of complete archive verification.

The `K7C003` [serial control](https://github.com/taco-jpg/p196-algorithm/actions/runs/51557017437) completed its exact-source build, official kernel replay, and endpoint axiom audits. The preceding 16 GiB and 32 GiB diagnostic attempts both retained explicit out-of-memory diagnostics. The successful control added only `-DElab.async=false` to a separate scratch Lake build profile; it preserved the original Lean sources, canonical configuration and unchanged verification gate. That result does not establish the cause of the earlier `K8C010` pilot failure, whose original compiler diagnostic was not retained, or establish that every other package passes under the same scheduling profile.

The already tested [guarded continuation controller](https://github.com/taco-jpg/p196-algorithm/tree/1e3032a0a1b4884cc0f2137c4360f3a2dc36491a) and its [operating guide](https://github.com/taco-jpg/p196-algorithm/blob/1e3032a0a1b4884cc0f2137c4360f3a2dc36491a/docs/ARCHIVE_SERIAL_CONTINUATION.md) reuse the original contract. They exclude the nine passing packages and the separately scheduled pilot, retain all failed history, and permit at most two retries. Live and pending archive workflows reserve their entire intended package scope, so a queued complete matrix prevents overlapping retries even before its jobs materialize. A normal controller push performs tests, planning and evidence collection only; actual retries require its guarded execution input. No successful package is inferred from a queued job, cached build object, or scheduling decision.

## Serial declaration elaboration in package jobs

The shared [package action](../.github/actions/verify-archive/action.yml) applies the
same [serial profile helper](../tools/archive_serial_profile.py) used by the
successful `K7C003` control. The helper uses the same implementation as controller
commit `1e3032a0a1b4884cc0f2137c4360f3a2dc36491a`; integration removes one redundant
EOF newline while preserving its parsed Python AST. It creates a separate
`lakefile.archive-serial.toml` as generated output in the temporary staged package's
Lean directory, adding
only `weakLeanArgs = ["-DElab.async=false"]`. The original `lakefile.toml`, Lean
sources, dependencies, toolchain and canonical input fingerprint remain unchanged.
The profile has its own recorded hash and is not represented as an original
mathematical input.

The Lake shim selects that profile only for `lake build` in the exact staged
package directory. `lake env` commands and builds in the separate official
kernel-checker project are forwarded unchanged. It verifies the original
configuration, preparation record and profile hashes before each selected build,
and records the requested and delegated command lines. The action then executes
the same canonical archive runner with the same 16 GiB address-space limit,
thread settings, timeout, full replay and endpoint-axiom acceptance requirements.
Its exit status remains the job outcome; preparing a profile is not a passing
verification receipt.

The demonstrated repair is `K7C003`, with its [canonical package artifact](https://github.com/taco-jpg/p196-algorithm/actions/runs/51557017437/artifacts/17759265905)
and [complete profile diagnostics](https://github.com/taco-jpg/p196-algorithm/actions/runs/51557017437/artifacts/17758991098).
The previously accepted packages remain accepted on their own exact receipts.
Every remaining package stays unverified until its normal build, official kernel
replay and axiom checks pass and aggregation accepts its source-bound receipt.
The profile does not guarantee that other resource failures, including the
unexplained earlier `K8C010` failure, are repaired. The action does not dispatch or cancel workflows; the existing caller's normal
push triggers and concurrency policy remain unchanged.

## Observed full-build attempt

The original corrected 62-endpoint [archive run 51513534539](https://github.com/taco-jpg/p196-algorithm/actions/runs/51513534539) completed with failure. Its `K8C010` pilot reached the final build targets but failed at `P196.BatchPrefix4K8.K8C010Branch`; rules passed, while full build, kernel replay 和 endpoint auditing did not all complete. The package matrix was skipped 和 complete aggregation failed. The [source-bound failure receipt](audit/archive_pilot_failure.json) retains the exact artifact identity 和 observed resource measurements.

The retained log identifies the failing module but omits the compiler's original diagnostic. Memory exhaustion is therefore not established merely by the large resident-memory measurement. Matching cached build progress can support a targeted diagnostic continuation; it cannot be counted as a completed package. Later attempts remain separate until their own exact-input reports are accepted. The archive is still **not fully verified**.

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
starts an attempt. The ordinary gate separately checks the current active module universe recorded in [VERIFICATION.md](VERIFICATION.md).

The archive workflow first produces an immutable plan for all **31 packages**.
Its independent pilot is `K8C010`: 2,589 archived modules, including the
historically measured 8.98 GB case. The other thirty packages run in a matrix
as soon as planning passes, with at most three matrix jobs plus the pilot.
`K8C010` appears only in the pilot, avoiding a duplicate package job. A failed
high-memory pilot no longer prevents independent smaller packages from being
checked 和 retaining their own evidence. Final aggregation still requires all
31 complete passing receipts, including the pilot; its acceptance criteria are
unchanged. Every package executes the exact-source full verifier.

Each package registers every source assigned to it, including files not imported
by its final module, together with its exact active dependency closure. The
runner rejects cross-package imports and unexpected namespaces. Across the
matrix, this covers **34,867 archived modules and all 62 final theorem endpoints**;
the union of active dependencies contains 16 modules. Source bytes and the active
registry remain unchanged.

Every job uses a 16 GiB per-process address-space limit, one Lean worker, one
kernel-replay worker and one module per replay invocation. The runner's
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
artifact is `archive-pilot-K8C010`; the other thirty matrix artifacts are
`archive-package-<package>`. Each package preserves:

- `archive-preparation.json`: exact source, dependency, registry, toolchain,
  build-configuration and verification-tool fingerprints;
- `verification.json`: the normal verifier's full phase report;
- `verification.log`: the current verifier's complete output;
- `receipt.json`: process result, report/log hashes, exact completion-marker
  presence, resource measurements and acceptance errors;
- `runner-resources.json`: observed runner capacity at preparation;
- `execution-profile/serial-profile/`: the profile receipt, exact Lake shim and
  per-call requested/delegated command evidence;
- `lakefile.archive-serial.toml`: generated by the [serial profile helper](../tools/archive_serial_profile.py)
  in the staged package's Lean directory. Its hash is recorded alongside the
  unchanged original configuration and input fingerprint.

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
