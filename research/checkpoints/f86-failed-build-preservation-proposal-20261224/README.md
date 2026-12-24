# Optional failed-build preservation proposal

This inactive project packet proposes preserving this repository's recognizable generated build products after a recorded terminal build failure. The helper labels every snapshot UNACCEPTED/PARTIAL. It contains no restore implementation, accepted-export inference or change to any Lean predicate.

The helper has been exercised only against temporary synthetic files. It has never read an active build tree or copied a genuine Lean object. The separately preserved synthetic receipt records nineteen passing filesystem tests. No current or frozen gate is changed by this proposal.

## Future integration

The step fragment is deliberately disabled, has no trigger or job, and uses unresolved path bindings. A future independent review must bind the actual build checkout, actual receipt directory, original canonical step ID, complete source/helper hashes, bootstrap identity and unchanged module count. The original canonical command remains unchanged. This proposal supplies no branch, activation configuration or ref update.

The caller must first wait for the canonical build subprocess to terminate and stop any other writer to that build tree. A failed step alone is insufficient: the helper also requires the exact known current source receipt and a genuine nonzero ACTUAL_BUILD_FAILED receipt from the unchanged build_capture.py schema. A runner loss, cancellation or verification-stage failure without those receipts is refused.

The optional steps retain the original gate failure. Their own continue-on-error setting applies only to preservation. They cannot turn the canonical gate into a pass, and they do not restore, save an Actions cache or write a repository ref.

## Scope and integrity

The only generated input root is lean/.lake/build in the explicitly bound repository. Eligible paths are recognizable P196 module products under lib/lean and ir, with the existing .olean/.ilean/.trace/.hash and generated .c suffixes. Native object files, binaries, unrelated namespaces and unknown extensions are excluded. Forbidden Git, key, environment and credential names are not read. Symbolic links, hardlinked files, nonregular objects, special mode bits and noncanonical paths are rejected.

The helper uses descriptor-relative no-follow opens. It compares the original inode, size, mode, modification/change times and link count; reads source content twice; checks the output hash; then compares the complete tree inventory and raw receipts again. It also checks that the input root paths still denote the same directories. This detects ordinary concurrent changes; it is not a filesystem-level atomic snapshot or proof that no writer exists.

Copies preserve source bytes and file modes. A manifest records every copied SHA256, byte count, file mode and used directory mode. The draft workflow packages only a successfully completed capture in a mode-preserving TAR before upload. The outer artifact ZIP may normalize the TAR file mode; its internal member modes remain recorded in the TAR and manifest.

On capture failure the helper retains a failure receipt and completed copies locally without a success manifest. The draft upload retains failure/intent/receipt metadata; it does not claim a durable object archive when capture or TAR packaging fails. Original gate diagnostics and the existing always-upload step remain independently required.

Limits are 100,000 inventory entries, 2 GiB per product, 4 GiB total copied bytes, 4 MiB per receipt and an unchanged 64 MiB free-space reserve. The input is never deleted or modified.

## Acceptance boundary

A stable copy does not establish that any object matches the current source, was fully compiled, passed the kernel, or is usable for imports. The snapshot is not a genuine accepted-object export and does not satisfy an inherited-prerequisite contract. Any later reuse would need its own reviewed restoration policy, ordinary Lake rebuilding against the actual selected sources, and the unchanged official replay and axiom checks. No such restoration is implemented or authorized here.

The original pilot, numerical data, checker predicates, verifier, toolchain, active workflow and current build outputs remain untouched.
