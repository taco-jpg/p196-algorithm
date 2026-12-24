# Pattern24507 hosted restoration only

This packet restores the exact official Lean 4.19 runtime/checker, 24 previously accepted CoreData/Trace imports, 15 smaller accepted imports, and the existing compiled Part022 object. It does not compile or replay any theorem. Part022 remains pending its first successful official replay and axiom audit.

The second restoration command reinstalls the exact accepted Core, AssemblyCore and Parts000–021 source/object/history archives. Full current import closures and stage-log digests must match their existing successful receipts. This lets the unchanged queue skip completed work.

## Inputs and commands

Download the three original GitHub artifacts into one directory as runtime.zip (17786433755), trace.zip (17775740504), and shared.zip (17776743590). Every outer ZIP is pinned by exact bytes and SHA-256 in plan.json or legacy_exports.json. The original runtime export had a catalog failure; its independently successful tooling export is preserved as such. No new checker is built.

Run these only on a fresh hosted machine where both original absolute workspace/runtime roots do not yet exist:

```sh
python restore_bootstrap.py --artifact-directory /path/to/original-artifacts --small-bundle archives/p196_41ada_pattern24507_bootstrap_imports.tar.gz
python restore_completed_increments.py --archive-directory archives
```

Set LEAN_SYSROOT to /workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain for the owning coordinator. Its unchanged helpers retain /workspace/scratch/41adaf5a294f and the exact original checker path. Only direct Lean/checker invocations are contemplated later; Lake dependency rebuilding is unnecessary. This package creates no ref or workflow and performs no proof invocation.

The coordinator must first complete only Part022’s missing replay/audit using its exact a9d50779… object; it may then run the unchanged reviewed queue on new Parts023–225. The failed Part022 replay is preserved with undetermined SIGKILL cause. No completed proof is to be repeated.

## Validation scope

controls.json records 22 restoration-source controls, including exact small archive receipt partition, corrupt pins, unsafe paths, ZIP duplicates/symlinks, and refusal to touch the existing live workspace. These controls execute no subprocess. The hosted full restoration has not yet run. The completed increment manifests represent prior proof evidence, not new acceptance here.
