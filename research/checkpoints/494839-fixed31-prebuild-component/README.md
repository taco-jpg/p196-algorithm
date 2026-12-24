# Fixed31 complete-output prebuild driver

Status: INDEPENDENTLY SOURCE-REVIEWED; bounded Python fixtures passed. Actual compiler/replay execution remains pending.

## Purpose

The original failed fixed31 attempt produced seven genuine objects but no official replays. This component preserves those seven objects plus112 accepted foundation objects. It prebuilds only the nine source repairs 和 fifteen formerly blocked modules, then invokes the unchanged canonical verifier on the resulting same objects. It does not create replay-ledger entries or infer mathematical acceptance.

The sole proof-repair map is root-owned Git blob `83fb880d51b77a622e03b9a112ed4dd2a5fc3b77`. This package contains an exact copy for reproducibility; it does not define a competing revision map.

## Entry point

```sh
python3 "$GATE_ROOT/gate/prebuild_monitor.py" \
  --repo-root . --record "$RUNNER_TEMP/w20-resource-monitor.json" -- \
  python3 "$GATE_ROOT/gate/prebuild_verify.py"
```

The adapter authenticates the original47a monitor file at `gate/resource_monitor.py`, then imports it without changing its bytes. The original process-observation, termination, inherited6GiB limit, one-worker settings,1200-second checks 和 main loop remain intact. A subclass adds the actual fixed31 scope 和 prior-object-cost guards. One continuous observer covers all prebuilds plus canonical verification.

## Required configuration 和 prior intake

The existing `gate.py` exposes `settings() -> (cfg, root)`. Its current Git/configuration/support-file checks remain authoritative.

Required configuration entries are existing `source_files`, `projects`, `topological_layers`, source closures, `canonical_command`, plus the exact `repair_map` pin supplied by runtime. Three additional support-file pins cover this driver, adapter 和 fixture source.

The driver consumes `w20-downstream-cache-binding.json` 和 the hash-bound `w20-partial31-intake.json`. The latter must have schema `p196-fixed31-seven-unreplayed-intake-receipt-v1`, status `UNACCEPTED_SEVEN_OBJECTS_RESTORED`, seven actual object identities,49 output files, original object-bound costs, unchanged6560-entry ledger, 和 no inferred acceptance. The cache binding must expose `unreplayed_reused_objects`, `prior_unreplayed_object_resources`, 和 `partial_retry_intake_sha256`.

## Execution contract

The driver parses imports with the unchanged canonical lexical parser. Every selected import must respect the pinned topological layers. Saved successful objects may depend only on other saved successful objects or the authenticated foundation.

Each required ready target receives exactly one `lake build MODULE` command, sequentially. Complete stdout 和 stderr stream directly to distinct files. A failed target blocks its dependent targets without invoking them; unrelated ready targets continue. Any failure or blocked target prevents canonical verification.

Before canonical verification, all31 actual output sets are saved in the driver receipt, while all833 pre-existing output files 和 the original replay ledger remain unchanged. The canonical command is exactly:

```text
python3 tools/verify.py --changed FULL_COMPARISON_BASE --report-json RUNNER_TEMP/w20-downstream-verification.json
```

No extra verifier argument, alternate checker or accepted-key seed is introduced. After the canonical command returns, the driver requires unchanged selected output bytes, unchanged foundation/seven-object bytes, unchanged source/policy inputs, 和 preservation of every existing ledger entry. Only canonical additions among the selected31 are permitted. The independent gate still requires the actual31 first replays 和63 endpoint audits.

## Durable outputs

Always preserve these paths immediately after any attempted driver invocation:

- `RUNNER_TEMP/w20-prebuild-verification.json`
- `RUNNER_TEMP/w20-prebuild-logs/` — complete per-target stdout/stderr plus canonical stdout/stderr
- `RUNNER_TEMP/w20-resource-monitor.json`
- `RUNNER_TEMP/w20-downstream-verification.json` when canonical execution produced it

The driver receipt explicitly distinguishes `PREBUILD_FAILED_CANONICAL_NOT_RUN`, `CANONICAL_RETURNED_ZERO`, `CANONICAL_RETURNED_NONZERO`, 和 `DRIVER_FAILED`. A zero return is not a mathematical acceptance receipt.

The resource record truthfully names the driver in `command`; `canonical_command` retains the exact six-argument verifier command. `monitor_sha256` remains the original47a hash. Additional fields bind `scope_adapter_sha256`, `scope_driver_sha256`, `driver_returncode`, `actual_canonical_returncode`, 和 `known_prior_plus_current_module_seconds`. The original `canonical_returncode` field is explicitly labeled as the enclosing monitored driver's returncode.

Seven original successful-object costs are added to their new replay costs. The old failed-source compilation/diagnostic history remains separate because those proof bodies changed. No original cost record is overwritten.

## Verification performed

The actual bounded Python run passed17 fixtures with a2GiB address-space cap. Fixtures test long full-output capture, genuine subprocess exit preservation, transitive blocking, independent continuation, exact canonical ordering, refusal of stale/redirected output paths, preserved-object compilation/replay scope, prior-plus-current1200-second bounds, original47a identity 和 the actual31/9/15/7 partition.

Only a Python byte-printing subprocess runs in the capture fixture. All Lake/canonical calls in orchestration fixtures are explicit mocks. No Lean, kernel replay, real cache installation, ref mutation or gate activation occurred during source construction or these fixtures.

Independent source/API review: Git blob `69d26395269ea098d1b0fed08c3ffcd24c354241`. The integrated gate/configuration/workflow still requires its separate exact binding review.
