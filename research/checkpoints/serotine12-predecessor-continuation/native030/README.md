# Positive-target direct gate: prepared, not launched

This packet contains a direct controller for the **five modules 和 eleven endpoints** archived in checkpoint `d0fe1b8a`. Its scope matches authoritative native slot030 allocation event1692. `PositiveTargetLocalControl` remains outside this gate. No native process has run during preparation.

The root agent must confirm slot030's service fence after the required preceding releases. Preparation, source review, a queue allocation, or this README does not claim that the service fence has been obtained. The controller records the root-provided queue reference; it does not join Serotine, acquire a lease, or use private credentials.

## Frozen bindings

| Artifact | SHA256 |
| --- | --- |
| `direct_controller.py` | `2dae5f330fe84886598f6026f72cd4bdfc957bc6fbd288d145d8dead30f06d7d` |
| `plan.json` | `38d1176bf1e213d4b2f658054944150d69880dc077afde678f1518416293497e` |
| `prepare_plan.py` | `b0a65e1895d1b6a976e3916d0c7aac736dd2683d05202dbd4504f92fd7220564` |
| `preparation_receipt.json` | `8641872c27a0c098528e0cb9f3f06cb27c712a68fc26d884df15971e0986053d` |
| `planned_commands.json` | `4de98cf054d092b894ac1fa40a41e4bd96c1ad33522246696a29ed56168a5823` |

Static preparation exited0. It parsed Python syntax without importing or invoking the controller, checked that the axiom-parser expression has the same AST as canonical `tools/verify.py`, checked all120 accepted source/object identities, checked all five frozen new source snapshots, 和 matched all eleven endpoints. The local Lean binary, official checker binary, 和 three bundled Lean shared libraries match their original runtime manifest. These are input checks; they establish no new Lean theorem.

## Exact process scope

For each target, in the frozen dependency order, the controller performs:

1. Strict Lean compilation with `-j1 -DwarningAsError=true -o P196/...olean P196/...lean`.
2. The existing official checker with `-v FULL.MODULE.NAME`. It requires exactly one `replaying FULL.MODULE.NAME` record. No descendant module may share that module-name prefix in the complete P196 closure. `--fresh` is not used, so accepted imported declarations are not replayed.
3. A separate Lean file importing the newly built module 和 issuing `#print axioms` for every registered endpoint. The canonical expression recognizes both axiom-bearing 和 axiom-free output. The exact endpoint set must appear once each, every process must exit0, 和 each axiom set must be contained in `{propext, Classical.choice, Quot.sound}`.

The complete planned argument lists, audit source text, working directories, 和 log paths are recorded in `planned_commands.json`. CPU 和 service-fence reference are explicit root-supplied launch arguments, because no service fence has been granted by this preparation.

## Reuse 和 isolation

The accepted closure is exactly the120 pairs bound by `closure_ready.json`, SHA256 `686e2d177a5add539bd82ffaf5472f90b7c9b45f55a03df248f14aec391ea41e`. It includes the original accepted `Positive` source/object `9adc7122…`/`457f7b19…`, with its existing intake receipt from commit `8caab81499614e359f6fa0341f526c9951575a6e`.

At a later authorized launch, accepted pairs are hardlinked into a fresh output directory. Their original permissions are not changed. Every original accepted source/object, every staged hardlink, every new source snapshot, every produced object, 和 the tools/control bindings are checked before every module 和 stage. Staged accepted files must retain their original inode identity. New target sources are copied from the frozen checkpoint; new objects are created only in the fresh run directory. Accepted dependencies are never compiled or replayed.

`LEAN_PATH` contains only the fresh staged closure, with the pinned local toolchain as sysroot. The controller refuses unexpected P196 sources or objects, unexpected P196 modules in the runtime, an existing output directory, an unaccepted dependency order, 和 a changed hash. It fetches no runtime, invokes no Lake command, changes no canonical policy, 和 writes no fabricated Lake trace or replay ledger.

## Limits 和 failure evidence

Native stages run sequentially on one explicitly selected allowed CPU. Each child has a2GiB `RLIMIT_AS`, a1200-second CPU limit, 和 a wall deadline no greater than1200 seconds or the remaining whole-gate budget. A whole-gate alarm caps the operation at3600 seconds. Logs record the declared per-process address-space limit; this is not a claim of a measured process-tree peak.

Receipts are updated before launch, after process creation, during fifteen-second waits, 和 after each stage. They retain exact arguments, process IDs, exit status, log hashes, timings, source/object hashes, 和 actual imported axiom inventories. Resource usage records label the cumulative child maximum RSS accurately.

The first failure or interruption ends the sequence. A produced but unaccepted current object is retained under `quarantine`; completed verified prefix objects 和 all logs remain. No later target starts after that failure. An interrupted receipt stays incomplete. An existing output directory is rejected without overwriting it. The controller signals only its own child process group.

No successful build, replay, audit, resource feasibility, or P196 resolution is predicted by this packet. The direct gate would be separate from canonical repository integration even if every requested stage later passes.
