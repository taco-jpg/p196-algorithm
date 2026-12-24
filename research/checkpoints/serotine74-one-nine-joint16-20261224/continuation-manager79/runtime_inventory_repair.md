# joint16 runtime inventory fault 和 proposed repair

**The failure is an inventory representation mismatch. No native process ran.** Original run51670314911/job159720841686, source45596b7, records `commands=[]` 和 `native_processes_started=0`, with19 dependencies/4 targets/16 endpoints. This review establishes no mathematical acceptance.

## Exact mismatch

| Inventory | Regular files | Recorded directories | Symlinks | Total |
|---|---:|---:|---:|---:|
| Original exported manifest | 4672 | 461 | 12 | 5145 |
| Filesystem after its required parent directories are created | 4672 | 467 | 12 | 5151 |

The exported manifest omits six structural parents:

- `runtime/checker`
- `runtime/system-libraries`
- `runtime/system-libraries/usr`
- `runtime/system-libraries/usr/lib`
- `runtime/system-libraries/usr/lib/x86_64-linux-gnu`
- `runtime/toolchain`

The archived hydrator creates these parents with `mkdir(parents=True)`, requires a fresh destination, verifies every listed record, 和 checks exact archive membership. The controller then runs `runtime.rglob('*')`, which includes the six parents, 和 incorrectly compares that entire set directly with the5145 manifest rows.

The runtime root itself is not a manifest row 和 is not a descendant returned by that rglob; it is not a seventh mismatch. Every recorded symlink target is a regular-file record, so directory-symlink traversal is not required for the derived set.

**Evidence qualification:** the failed controller did not emit an actual-key listing. The exact six-name difference is a static derivation from immutable manifest/hydrator bytes, consistent with observed successful hydration. It is not a fresh runtime probe.

## Proposed repair

The unified diff adds an exact six-name `runtime.implicit_parent_directories` contract field. The controller requires that set to equal the missing ancestor closure of the unchanged hash-pinned manifest. It then requires **full equality** against manifest records UNION those exact six names. No subset check or blanket directory exemption is used.

Each implicit parent must be an ordinary directory. Its actual mode bits are recorded before native work 和 required unchanged afterward; no historical mode pin is invented for an unrecorded directory.

The original5145 per-record checks are textually unchanged: file hashes/sizes/modes, explicit directory modes, symlink target/containment,4672 regular files, 和1832847521 regular bytes. Existing runtime checks still run before 和 after the native scope. Evidence reports the manifest-record 和 filesystem-entry counts separately.

| Control | Original SHA256 | Proposed SHA256 |
|---|---|---|
| Controller | `fda4e3dfebe444c4825c3079a0c6b1335c8d2c175572d74d4c759ae0147d059c` | `e5ebba8224e22e3eca9723338fd32232e4340a6acaa2d17167869b8ea0fc34d9` |
| Contract | `584375ae32111744b60158af1b9c5702a9097d3fa7ef9b8efe9ab2cf7076ff3e` | `5c207ec0f26a88f4c7eb65f54dc560372f6658d65fa5ed2cce18ae819ef6e523` |

Contract changes are limited to `runner_sha256` 和 the six-name list. `full_runtime_entries` remains5145. Compiler/checker/hydrator/bundle/export/source/endpoint/dependency identities remain unchanged.

74 remains sole executor.74 must review/apply the diff 和 refresh the finite packet/transport/publication hashes for changed controller/contract bytes. The diff must not be inserted beneath stale frozen packet hashes. This review has not modified74’s source or packet, activated a publisher, or launched a gate.

## Specific static validation

Metadata-only set checks reproduce the original mismatch 和 repaired equality. Removing a pinned file, adding an unlisted file, or adding an unlisted directory still fails equality. Python AST parsing confirms the candidate is syntactically valid; AST comparison confirms every method/constant outside `Gate.runtime_inventory` is unchanged. No controller, runtime executable, or broad test harness was run. No runtime tree was rebuilt.

## Manifest locator/schema for71

71’s separate disabled global3/9 scope remains separate.

- Artifact17802428575:29929623B, SHA256 `dc5247c39d5df2a6165e5142094895bff07ff67cd5e5dbbdfd1fa399211b071a`.
- Exact ZIP member: `workspace/scratch/ffba608bf883/native_runtime/export_evidence/runtime_manifest.json`.
- Manifest:1755326B, SHA256 `7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9`.
- Schema value: `p196-runtime-export-v1`; record array: `files`.
- Byte-exact local review copy: `/workspace/scratch/9f9f0ea55a78/manager79-handoff/joint16_failure_intake/archived_runtime_manifest.json`.

Reading this exact member does not require reconstructing or decompressing the original561113965B runtime bundle. Exact representative records are:

```json
{
  "file": {
    "bytes": 511,
    "mode": 420,
    "path": "runtime/checker/.github/workflows/test.yml",
    "sha256": "799694b57fabc9a4c57db0b3830691a60b68653ff493a35f86d66e4ee44c240a",
    "source": "/home/runner/work/_temp/ffba-native-official-checker/.github/workflows/test.yml",
    "type": "file"
  },
  "directory": {
    "mode": 493,
    "path": "runtime/checker/.github",
    "source": "/home/runner/work/_temp/ffba-native-official-checker/.github",
    "type": "directory"
  },
  "symlink": {
    "path": "runtime/toolchain/lib/libLLVM-15.0.1.so",
    "source": "/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/lib/libLLVM-15.0.1.so",
    "source_target": "libLLVM-15.so",
    "target": "libLLVM-15.so",
    "type": "symlink"
  }
}
```

Modes are present on file/directory records. Symlinks instead carry exact `target` 和 provenance `source_target`; no file-byte or mode pin is invented for them.

## Preservation

The original small controller, contract, hydrator, result, hydration receipt, export receipt, 和 full manifest are preserved byte-exact in this intake directory. The patch, static finding, 和 validation are separate artifacts. Exact control bytes 和 all review texts are cached in functions.store. The full1.75MB manifest is preserved on disk; its identity/schema metadata, not its full content, is cached in functions.store.

The original failed native0 attempt remains a failure record. Static repair is not proof acceptance.
