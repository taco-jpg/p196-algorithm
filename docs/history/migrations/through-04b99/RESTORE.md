# Restoring exact original research contexts

The current subject tree is the navigation and preservation view. Frozen source files retain their original namespaces, imports, commands, attribution and historical outcomes. Restore their original path context before attempting reproduction; relocation alone supplies no compilation or kernel-replay credit.

## Exact fixed snapshot

The intake commit retains original `04b99ea23a1c4969911b204d83282d55bc7fdf35` through Git ancestry. In a local repository containing that commit, a source-only archive can be created without any network or Actions request:

```sh
git archive --format=tar --output=/tmp/p196-original-04b99.tar 04b99ea23a1c4969911b204d83282d55bc7fdf35 research/checkpoints/2fda-native-symbolic research/checkpoints/ffba-left-tail-verified52 research/checkpoints/direct196-5c8c
```

For a specific original package, replace the path operands with its exact original package path from `path-versions.json`. For an intermediate version, select the exact `occurrences[].commit` and original path from the expanded version map. Each occurrence already records the exact snapshot commit containing that version: `before` names the preceding snapshot itself, and `after` names the changed snapshot. Use that literal commit directly; do not move a `before` occurrence back by another parent. The full 73-stage history and all nine before-images are retained. These are source-restoration commands, not instructions to execute historical workflow controllers or reuse their grants.

An individual payload can be recovered exactly from its Git object identity:

```sh
git cat-file blob FULL_ORIGINAL_BLOB_SHA > /tmp/original-payload
```

Substitute the literal 40-character `original_tuple` blob from the complete version map. Verify the Git blob identity, byte count and mode before using the output. Do not infer that two historical roles or mathematical results are equivalent merely because their byte payloads match.

## Dependency and native obligations

The source-module map retains every original import. The original status map retains exact module names, source pins, type-audit bodies, original object pins, toolchain/checker paths, command arguments, resource limits and accepted-parent bindings. Rebuild a dependency-complete original package with the pinned Lean 4.19 toolchain and the original warning, thread, timeout and memory guards. Missing suppliers, private-name identity dependencies, absolute hosted paths and source-only archives require explicit resolution before execution. No missing supplier may be reconstructed from a theorem name or replaced by a related source.

For a new canonical module identity, use the corresponding mathematical package, update imports and registry entries, preserve public statements, and obtain fresh compilation, official same-object replay and axiom audits. Original pass records do not discharge these changed-identity obligations. A Guard source/type admission with `separate_official_object_checker:false` remains without official-object replay until a real new check is recorded.

Three older left-tail source bodies occur completely inside the retained exact receipt fields rather than as changed standalone source leaves. Their `source_body_origin` and receipt identities are in `original-status.json`; extract the exact recorded source text and verify its stated Git/SHA256/byte identity. The receipt body is preserved in the subject tree. No separate source leaf or new native result is invented.

## Compact correspondence

`path-versions.json` has named content, version and occurrence columns, unique path and commit dictionaries, and an exact expanded-body identity. The included pure decoder verifies that identity while expanding the complete correspondence. `original-status.json` and `source-module-map.json` remain ordinary complete JSON. The matrix changes storage only; every original path, version occurrence, typed identity and destination survives the inverse.

All local restoration output belongs outside the canonical subject tree unless a separate reviewed change deliberately adds it. Public reference, preservation, catalog, schema and native checks remain mandatory for final repository acceptance. P196 remains unresolved.

Decode the complete correspondence with the standard Node.js libraries, writing a new file outside the repository:

```sh
node docs/history/migrations/through-04b99/decode-path-versions.mjs docs/history/migrations/through-04b99/path-versions.json /tmp/p196-04b99-path-versions.json
```

The decoder checks the exact expanded Git/SHA256/byte identity and refuses to overwrite an existing output. This command only expands metadata; it executes no research source, native verifier, network call or workflow.
