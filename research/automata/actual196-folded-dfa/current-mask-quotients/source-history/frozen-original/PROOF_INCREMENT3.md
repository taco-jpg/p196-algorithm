# Accepted proof increment 3

This frozen checkpoint contains 46 accepted new modules: the 45 modules in
the runtime agent's HANDOFF plus CurrentMaskDeep051. It records 35 unique
candidate-graph exclusions, including the round051 alias obstruction. The
exact 337-state graph is also excluded for every terminal-bit assignment;
that bridge does not count as an additional unique graph. P196 remains open.

Three earlier accepted support modules, CurrentMaskQuotient,
CurrentMaskInstanceData, and CurrentMaskInstance, are included for recovery.
Thus the archive contains 49 accepted sources and 49 exact accepted objects.
All verification receipts, original failed attempts, superseded full-table
drafts, source snapshots, registry drafts, and relevant extraction data are
preserved. Failed or incomplete material is explicitly classified and is
never presented as accepted. Pending round046--050 work is outside this freeze.

No compiler, kernel replay, or proof audit was rerun during packaging. Source
and object hashes were matched to the original successful receipts. Registry
JSON is a draft: publishing this checkpoint does not modify the active source
tree or active registry. Every exposed Lean source has a .lean.in suffix.

## Recovery

RECOVERY_MANIFEST.json records the archive digest and ordered base64 parts.
Concatenate recovery/recoveryNNN.b64 in manifest order, base64-decode, and
check the compressed archive hash before extracting. ARCHIVE_CONTENTS.json
inside the tar archive records every payload member's exact byte hash,
classification, and original path. File names and contents are deterministic:
sorted tar order, zero timestamps, uid/gid zero, and fixed mode 0644.

Restore accepted .lean.in files to their manifest original source paths in
an isolated Lean4.19.0 project, removing only the final .in suffix. Restore
objects to their original .lake/build/lib/lean paths and verify their hashes.
The dependency manifests and baseline runtime-copy provenance identify the
pre-existing accepted dependencies. Historical failed source snapshots remain
in evidence directories. Do not place those snapshots in the active build.

## Formal scope

Sparse refutations quantify over every DFA satisfying their listed original
transition equalities. All unlisted transitions and all terminal masks remain
arbitrary. External matrix extraction and hash provenance are documented
separately; sparse assumptions are explicit in the Lean statements. The
Original337 module additionally binds the already-accepted full 337-state
literal transition table and excludes every final-bit choice for that graph.
No passing positive invariant, all-time digit bound, or P196 verdict is claimed.
