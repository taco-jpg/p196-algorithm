# Reproducing the historical Lean archive

The active project and the historical `math_v7.zip` package are different source
universes. The [active verification record](../VERIFICATION.md) covers registered
modules on `main`. The archive contains **34,867 additional Lean files**, with
**31 final modules and 62 final theorem endpoints**. Its historical README reports
Lean checks in October 2026, but these are not a current full-build receipt.

The ZIP remains unchanged. Its checksum is
`2518bcfca41540e9280a62b4f01328d1831fb13582f13c2e8569d2cd658aaa50` (SHA-256).
The [member catalog](../catalog/archives.csv.gz) records every archived member and its
content hash.

## Collected package receipts and serial continuation

The [current owner ledger](../audit/archive_current_owners.json) is a point-in-time observation at `2026-12-24 15:35:00 UTC`: all 14 uncovered packages had owners, with four running and ten queued-only. It is not an execution permit. Refresh exact package/run/job ownership immediately before any launch; a live or queued owner, or an already accepted receipt, prevents a duplicate compiler run. This dated ownership observation does not add to the accepted totals below.

The [accepted partial aggregate](../audit/collected/archive_continuation_51571092675/accepted-17-aggregate.json), [independent validation](../audit/collected/archive_continuation_51571092675/accepted-17-validation.json) and [current continuation record](../audit/archive_parallel_continuation.json) account for **17 passing packages, covering 5,053 of the 34,867 archived modules and 34 of 62 final endpoints** under the original pinned `f0226331` verification contract. The accepted packages are `K7C000`, `K7C001`, `K7C002`, `K7C003`, `K7C004`, `K7C005`, `K7C006`, `K7C007`, `K7C008`, `K7C009`, `K7C010`, `K7C011`, `K7C012`, `K7C013`, `K7C014`, `K7C016` and `K7C018`. The unchanged canonical aggregator checked the exact collected receipts without rerunning Lean. Complete archive acceptance still requires the remaining 14 packages; original failures remain preserved separately from later successful receipts.

The separately published [17-package collection receipt](../audit/archive_collection_17.json) records the same 17 packages / 5,053 archived modules / 34 endpoints from selection run `51596565690`, job `159474650433`. It independently reconciles the retained source, dependency, input, report and log identities without invoking the compiler again. The complete aggregator still returns failure because 14 packages remain missing or unverified. Its separate `K8C004` retry was recorded as running at the receipt's `2026-12-24 13:40:34 UTC` observation; that retry is not accepted or included in these totals. The earlier collection records and failed attempts remain unchanged.

### Historical ten-package observation

The following paragraph preserves the earlier accepted scope and its then-current remainder; the 17-package scope above is current.

The [accepted partial aggregate](../audit/collected/archive_continuation_51571092675/accepted-10-aggregate.json) and [current continuation record](../audit/archive_parallel_continuation.json) account for **ten passing packages, covering 2,110 of the 34,867 archived modules and 20 of 62 final endpoints** under the original pinned `f0226331` verification contract. The passed packages are `K7C000`, `K7C001`, `K7C002`, `K7C003`, `K7C004`, `K7C007`, `K7C008`, `K7C013`, `K7C016` and `K7C018`. The independently validated K7C004 receipt adds 329 archived modules and two endpoints to the prior nine-package cohort. The [collection record](../audit/history/archive-verification/archive_receipt_collection.json) retains the earlier nine-package observation; complete archive acceptance still needs the remaining 21 packages.

The earlier nine-package [receipt collection run](https://github.com/taco-jpg/p196-algorithm/actions/runs/51568891893) passed its scheduling and collection job, including 26 controller regression tests. The unchanged canonical archive aggregator separately returned **failure**, because **22 packages were then missing or unverified** and the verified source union does not cover the ZIP. Its [retained collection artifact](https://github.com/taco-jpg/p196-algorithm/actions/runs/51568891893/artifacts/17761875203) keeps the accepted receipts together with the unsuccessful historical attempts. Workflow success is not a claim of complete archive verification.

The `K7C003` [serial control](https://github.com/taco-jpg/p196-algorithm/actions/runs/51557017437) completed its exact-source build, official kernel replay, and endpoint axiom audits. The preceding 16 GiB and 32 GiB diagnostic attempts both retained explicit out-of-memory diagnostics. The successful control added only `-DElab.async=false` to a separate scratch Lake build profile; it preserved the original Lean sources, canonical configuration and unchanged verification gate. That result does not establish the cause of the earlier `K8C010` pilot failure, whose original compiler diagnostic was not retained, or establish that every other package passes under the same scheduling profile.

The already tested [guarded continuation controller](https://github.com/taco-jpg/p196-algorithm/tree/1e3032a0a1b4884cc0f2137c4360f3a2dc36491a) and its [operating guide](https://github.com/taco-jpg/p196-algorithm/blob/1e3032a0a1b4884cc0f2137c4360f3a2dc36491a/docs/ARCHIVE_SERIAL_CONTINUATION.md) reuse the original contract. The historical plan excluded its then-passing packages and live pilot. Current scheduling must consult the exact accepted/current package inventory, exclude every accepted package and any live or pending overlap, retain failed history, and obey the controller's retry bound. Live and pending archive workflows reserve their entire intended package scope, so a queued complete matrix prevents overlapping retries even before its jobs materialize. A normal controller push performs tests, planning and evidence collection only; actual retries require its guarded execution input. No successful package is inferred from a queued job, cached build object, or scheduling decision.

## Serial declaration elaboration in package jobs

The shared [package action](../../.github/actions/verify-archive/action.yml) applies the
same [serial profile helper](../../tools/archive_serial_profile.py) used by the
successful `K7C003` control. The helper retains the exact accepted controller bytes from
commit `1e3032a0a1b4884cc0f2137c4360f3a2dc36491a`; the concurrently published
copy differs only by one final blank line and has the same parsed Python AST.
Keeping the accepted bytes preserves the existing receipt identity. It creates a separate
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

The original corrected 62-endpoint [archive run 51513534539](https://github.com/taco-jpg/p196-algorithm/actions/runs/51513534539) completed with failure. Its `K8C010` pilot reached the final build targets but failed at `P196.BatchPrefix4K8.K8C010Branch`; rules passed, while full build, kernel replay and endpoint auditing did not all complete. The package matrix was skipped and complete aggregation failed. The [source-bound failure receipt](../audit/history/archive-verification/archive_pilot_failure.json) retains the exact artifact identity and observed resource measurements.

The retained log identifies the failing module but omits the compiler's original diagnostic. Memory exhaustion is therefore not established merely by the large resident-memory measurement. Matching cached build progress can support a targeted diagnostic continuation; it cannot be counted as a completed package. Later attempts remain separate until their own exact-input reports are accepted. The archive is still **not fully verified**.

## Completed source preflight

The 2026-12-23 audit prepared the exact archive together with all 6,387 active
modules. All **41,254 source modules in 470 registered groups** passed the
repository's source rules. The archive uses three direct active imports, with a
complete active dependency closure of 16 modules; no project-source import was
missing. The earlier helper's eight regression tests also passed.

The [machine-readable receipt](../audit/history/archive-verification/preflight-2026-12-23.json) records the
archive, helper and copied verifier hashes, source-manifest fingerprints and exact
source-rule output. It separately records **compilation, kernel replay and
endpoint axiom auditing as not run**. The successful source preflight does not
establish that the historical certificates compile against the current foundation.

## Consolidated preparation and audit scopes

The [archive-focused source receipt](../audit/archived_source_rules.json) separately
covers **34,883 modules**: the archive and its 16 active dependencies. It also
records compilation, kernel replay and endpoint auditing as not run. The expanded
41,254-module receipt above retains the counts and helper hash of the earlier
implementation; it is not silently relabeled as the narrower run.

[verify_archive.py](../../tools/verify_archive.py) is now the sole preparation and
full-run implementation. It preserves source bytes, resolves the exact active
closure, copies both `verify.py` and its runtime dependency `lean_source.py`, and
registers all **62 final theorem declarations**. This includes the ancestry
statements omitted from the archive's 31 historical `#print axioms` commands;
those original printed names remain recorded as provenance. Registration for
audit does not establish a theorem.

## Automated package verification and complete coverage

The single [archive workflow](../../.github/workflows/verify-archives.yml) runs
independently of the active-project gate. Its [GitHub Actions page](https://github.com/taco-jpg/p196-algorithm/actions/workflows/verify-archives.yml)
shows each attempt. Changes to the archive, verifier and support files, workflow,
pinned configuration or active Lean sources trigger it; **Run workflow** also
starts an attempt. The ordinary active universe has complete exact-source coverage for 6,905 modules through the successful full 755 base and exact original changed-source gates. This does not verify the separate archive. See [current active verification](../VERIFICATION.md#current-active-verification).

The archive workflow first produces an immutable plan for all **31 packages**.
Its independent pilot is `K8C010`: 2,589 archived modules, including the
historically measured 8.98 GB case. The other thirty packages run in a matrix
as soon as planning passes, with at most three matrix jobs plus the pilot.
`K8C010` appears only in the pilot, avoiding a duplicate package job. A failed
high-memory pilot no longer prevents independent smaller packages from being
checked and retaining their own evidence. Final aggregation still requires all
31 complete passing receipts, including the pilot; its acceptance criteria are
unchanged. Every package executes the exact-source full verifier.

Each package registers every source assigned to it, including files not imported
by its final module, together with its exact active dependency closure. The
runner rejects cross-package imports and unexpected namespaces. Across the
matrix, this covers **34,867 archived modules and all 62 final theorem endpoints**;
the union of active dependencies contains 16 modules. Source bytes and the active
registry remain unchanged.

Every job retains a 16 GiB per-process address-space limit and requests
`LEAN_NUM_THREADS=1`, one kernel-replay worker and one module per replay invocation.
That Lean pool setting is not a measured or enforced bound on operating-system
threads; the separate serial-control measurements below retain their actual scope. The runner's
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
- `execution-profile/serial-profile/`: the profile receipt, exact Lake shim and per-call requested/delegated command evidence;
- `lakefile.archive-serial.toml`: generated by [the serial profile helper](../../tools/archive_serial_profile.py) in the staged package's Lean directory; its hash is recorded alongside the unchanged original configuration and input fingerprint.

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

[prepare_archive_audit.py](../../tools/prepare_archive_audit.py) is a compatibility
CLI delegating to the canonical runner. It has no separate extraction, import or
registry implementation and never starts a build:

```bash
python3 tools/prepare_archive_audit.py --plan
python3 tools/prepare_archive_audit.py /tmp/p196-math-v7-audit
```

It now produces `archive-preparation.json`. The older `archive-audit.json`,
`archive-imports.json` and `active-inputs.json` names describe only the completed
expanded preflight; its exact fingerprints remain in the
[historical expanded receipt](../audit/history/archive-verification/preflight-2026-12-23.json).

```bash
python3 -B -m unittest discover -s tools -p 'test_verify_archive.py'
python3 -B -m unittest discover -s tools -p 'test_prepare_archive_audit.py'
```

The [archive-focused audit](LEAN_SOURCES.md) retains the package counts,
source-check receipt and historical resource context. The [archive history](README.md)
separately covers old Git tags and failed drafts. This runner handles the identified
`math_v7` format; it does not claim to compile every historical Git revision.

## Current continuation and failed-build recovery


K7C003 also failed under its 16 GiB per-process address-space cap. The preserved diagnostic records an explicit out-of-memory failure, largest sampled virtual size of 15.8546 GiB and largest sampled per-process resident size of 2.9610 GiB. Those maxima came from different processes at different samples; neither is a guaranteed instantaneous peak. Low sampled resident usage does not rule out exhausting the virtual-address allowance. The measurements support a controlled retry but do not establish virtual-limit causation, physical RAM exhaustion or a cgroup OOM kill. Its exact cache-save evidence remains preserved. Subsequent exact-key observations found no reusable cache; the source-bound preservation attempt produced metadata only.

The later [32 GiB cold retry](https://github.com/taco-jpg/p196-algorithm/actions/runs/51546968715), [job 159309395679](https://github.com/taco-jpg/p196-algorithm/actions/runs/51546968715/job/159309395679), failed at the build stage after 14 controller tests and metadata/preparation checks passed. The retained stdout reports `P196.BatchPrefix4.K7C003Branch` with `INTERNAL PANIC: out of memory`; replay and final endpoint audit did not run. The f022633 proof fingerprint and preparation bytes are unchanged. This attempt supplies no successful archived compiler receipt. That failed attempt's retained history contains cache-save logs, metadata and receipts; its compiled `.lake` progress was not recovered. The later [cache audit and preservation record](../audit/archive_parallel_continuation.json) records the absent exact key and metadata-only preservation outcome.

### Completed serial K7C003 receipt

The later [serial run 51557017437](https://github.com/taco-jpg/p196-algorithm/actions/runs/51557017437) passed the unchanged canonical f022 package gates at the original **16 GiB per-process address-space cap**: 649 archived modules plus 16 exact active dependencies, 665 fresh official kernel replays and both final endpoints. The execution profile uses `-DElab.async=false` for the selected project build; original Lean source bytes, endpoint contracts and acceptance rules remain unchanged.

[The exact collector validation](../audit/collected/archive_K7C003_serial_51557017437/validation.json) binds the original reports, logs, source fingerprint and artifacts. [Collector run 51565707930](https://github.com/taco-jpg/p196-algorithm/actions/runs/51565707930) performed no Lean compilation or replay. An earlier collector failed a metadata assertion after canonical package acceptance; its separate failure remains recorded.

The new serial diagnostic sampled at most seven OS threads overall and five for Branch, compared with the earlier sampled global 342/754-thread observations. These are sampled measurements, not guaranteed instantaneous bounds or a reassignment of earlier global peaks to Branch. The completed serial run's 4,742 progress files were restored and hash-validated from their exact transport. This newly recovered progress is distinct from the unavailable earlier failed-attempt cache; transport restoration itself makes no proof-acceptance claim.

### Historical ten-package stage: accepted K7C004 receipt

At the ten-package stage, the independently validated K7C004 packet extended acceptance by 329 archived modules and two endpoints. Its source-bound report/artifact checks are recorded in [the accepted ten-package aggregate](../audit/collected/archive_continuation_51571092675/accepted-10-aggregate.json) and [current continuation evidence](../audit/archive_parallel_continuation.json). This addition does not change the original ZIP, f022 input contract, the nine earlier package receipts, or any failed outcome. The ten-package total is 2,110 archived modules and 20 endpoints; the full 31-package aggregate remains incomplete.

### Earlier independent package receipts

Independent source/report validation also accepted K7C013, K7C016 and K7C018. The earlier K8C010 and K7 failures remain failed, including the newly inspected K7C012, K7C014 and K7C015 receipts. Neither a later package success nor a retry erases those outcomes. The [consolidated artifact history](../audit/history/historical_archive_ci_f022_20261224.tar.gz) preserves exact receipts, logs and source identities.

The [preserved resource measurement record](../audit/archive_parallel_continuation.json) retains the earlier K7C003 diagnostic without replacing its original continuation report. Its SHA-256 is `dfefbe9a07a74a073551aa68d56a17d19db17a32c6174e43263baabd02300ef6`. Archive proof bytes, endpoint contracts and whole-package acceptance requirements remain unchanged. All 31 matching successful receipts, 34,867 source members and 62 endpoint audits are still required for complete acceptance.

### Historical continuation launch

The launch description below is retained as history. Its pilot-running wording records the observation at that launch; the pilot has since failed, and no K8C010 package is included in current accepted coverage.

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
[continuation record](../audit/archive_parallel_continuation.json) identifies the
branch, commit, workflow hash and run. This changes execution scheduling without
changing the proof sources, acceptance rules or mathematical claims.
