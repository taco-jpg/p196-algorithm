# Hosted83 controller

Status: prepared for independent review. No native command or ref mutation was executed during preparation. Root31 is the sole intended hosted executor under manager59 directive2269. The mathematical source remains unchanged at5538ee9d, with the exact ccdc3c42 plan 和83 endpoints.

## Entry point 和 paths

Use `hosted_controller.py`; the adapted runner is an internal component. All configurable arguments are filesystem paths. The target, source/plan pins, six accepted import pairs, resource limits, 和 stage order are fixed in `controller_manifest.json`.

```bash
python3 -B /path/to/controller/hosted_controller.py \
  --bundle-root "$RUNNER_TEMP/p196-r31-bundle" \
  --runtime-root "$RUNNER_TEMP/p196-r31-runtime-extraction" \
  --export-dir "$RUNNER_TEMP/p196-r31-export"
```

`--bundle-root` is the flat checkpoint-v3 extraction directory, containing `lean/`, `data/`, `logs/`, 和 the other archive entries. The controller requires the target source SHA256 `5538ee9d7670c4f2fc85ec1f3c0f33b6162f26a1191e7fc6d089644cb7883edb` 和 plan SHA256 `ccdc3c4273cc5db4ef67619eea2a1f50e5e7f809dcbc593970f448f2621f5fb0`. It requires a fresh target object path 和 preserves any pre-existing target logs before launch. The six accepted import pairs are reused; no42-action gate is invoked.

`--runtime-root` is the extraction **parent containing `runtime/`**. Expected paths are:

| Purpose | Relative path |
|---|---|
| Lean | `runtime/toolchain/bin/lean` |
| Checker | `runtime/checker/.lake/build/bin/lean4checker` |
| LEAN_SYSROOT | `runtime/toolchain` |
| Runtime library directories | `runtime/toolchain/lib/lean`, `runtime/toolchain/lib` |

The controller prepends the two library directories to the inherited `LD_LIBRARY_PATH`. The runner supplies its unchanged `PATH`, `LEAN_PATH`, `LEAN_NUM_THREADS=1`, 和 `LEAN_SYSROOT` environment settings for each stage.

Use the existing verified runtime hydrator to download/extract provider artifact17786433755 from run51633588102. The outer ZIP, runtime tar, full manifest, export receipt, Lean executable, 和 checker hashes are recorded in the controller manifest. Hydration remains a separate workflow step with full archive verification; the controller performs no download, build, or native probe. Runtime packaging success 和 catalog failure remain distinct, with zero mathematical proof credit.

## Verification remains unchanged

The retained original runner has SHA256 `741973f699698796d727a7ea3b321fb201d8409d8ccd905f95a3af2f4321fef2`. Its adapted copy changes only three machine-local path defaults 和 four explicit path arguments/assignments. `minimal_diff.patch` shows the entire delta. All eight other function bodies, including `prepare`, `parse_axioms`, 和 `run_stage`, remain byte-identical.

The controller invokes one module, with `--memory-gib 3 --timeout 1200 --stages compile replay audit`. Existing checks retain:

- strict compilation with one thread, `-s65536`, 和 warning-as-error;
- the official verbose checker replay of the same object;
- an imported audit of the exact83 planned endpoints, using the same axiom parser 和 allowed axiom set;
- 3GiB child address space, 64MiB soft/hard OS stack, 和1200 seconds per stage;
- explicit worker-stack flags for compile/audit only; the checker command remains unchanged;
- exact source, object, import-closure, 和 stage-log hash binding.

The controller never declares mathematical acceptance. Runner exit status, complete stage receipts, official replay, imported audit, 和 independent evidence intake determine the result.

## Failure-safe evidence export

Normal success, nonzero runner exit, timeout, 和 caught controller exceptions reach the final exporter. Existing stage receipt status is copied exactly. A failed or incomplete stage is never relabeled as passed. Any produced target `.olean` is exported regardless of later-stage outcome, together with the six accepted import pairs, exact source/plan, full stage logs, actual receipts, audit source, controller log, prior target-log snapshot, 和 provenance.

The archive is `P196_Serotine31_Hosted83_Evidence.zip`, accompanied by an inventory 和 export receipt. A produced target object is a candidate until every required gate succeeds. Export status itself conveys no proof acceptance. Before export, the controller receipt records the runner-phase result 和 explicitly pending export status. After export, the outer `controller_receipt.json` records the actual final controller return code, including export failure. The workflow's final export-only step captures that completed receipt into the ZIP; complete-directory upload retains it even if ZIP creation fails.

The workflow must also run the following as an `if: always()` post-step, then upload the complete export directory 和 raw target logs as a final `if: always()` artifact step:

```bash
python3 -B /path/to/controller/hosted_controller.py \
  --bundle-root "$RUNNER_TEMP/p196-r31-bundle" \
  --runtime-root "$RUNNER_TEMP/p196-r31-runtime-extraction" \
  --export-dir "$RUNNER_TEMP/p196-r31-export" \
  --export-only
```

Export-only mode does not import or invoke the runner, Lean, or checker. It also works after preflight failure. Retain the original run-step failure status; a successful export does not make a failed native job successful. Raw-log upload remains useful if a hard process/job termination prevents final ZIP creation. Sudden host loss cannot establish a stage outcome.

## Prior attempts 和 review scope

Local attempt001 failed compilation at the historical f19 source; no object/replay/audit resulted. Local attempt002 used5538, but its workspace reset before a completion receipt was recovered. Its status remains unknown. Both are recorded in the manifest, 和 available exact historical files are exported. No attempt002 receipt is manufactured.

`static_manifest.json` records Python syntax checks, byte-identical verifier functions, unchanged verification conditions, fixed source/plan pins, 和 zero preparation-time native calls. Root owns workflow/ref publication, archive transport, final independent review disposition, 和 launch.
