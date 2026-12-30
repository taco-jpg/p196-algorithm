# Reproducing archived research at its original identity

The subject archives preserve sources, manifests, logs, audit drivers, failed attempts, and pending work from the original repository layout. A historical README can refer to `research/checkpoints/...`, a module search path, or a local evidence directory that differs from its present subject location. Use an isolated worktree at the exact original snapshot to reproduce that record. The subject directory is the reading and custody location; it does not create compatibility directories or admit its archived sources into active Lean.

## Fixed original snapshots

| Intake | Exact original commit | Preservation record |
| --- | --- | --- |
| First concurrent archive intake | `126967e788dd32598dbf63c6974dee38640b2a04` | [First intake ledger](../audit/concurrent_archive_intake.json) |
| Second concurrent archive intake | `150879adbd4c6903b98dae269e22161458c384e8` | [Second intake ledger](../audit/concurrent_archive_intake_second.json) |

The second interval is the exact addition of 1,446 original paths in 19 packages between these commits. The ledgers retain original paths and file identities, current destinations, and any separately recorded navigation edits. The original commits preserve the complete original layout, including historical README commands. A current README notice or repaired Markdown link does not change what the original command verified.

## Create detached scratch worktrees

Run the following from a clone that already contains both exact commits. If either `cat-file` check fails, stop and obtain that exact repository snapshot through the maintained repository distribution before proceeding. This setup does not fetch a moving branch, run a build, or change the current checkout.

```sh
set -eu
archive_repo=$(git rev-parse --show-toplevel)
archive_scratch=$(mktemp -d "${TMPDIR:-/tmp}/p196-archive-reproduction.XXXXXX")
git -C "$archive_repo" cat-file -e "126967e788dd32598dbf63c6974dee38640b2a04^{commit}"
git -C "$archive_repo" cat-file -e "150879adbd4c6903b98dae269e22161458c384e8^{commit}"
git -C "$archive_repo" worktree add --detach "$archive_scratch/first" "126967e788dd32598dbf63c6974dee38640b2a04"
git -C "$archive_repo" worktree add --detach "$archive_scratch/second" "150879adbd4c6903b98dae269e22161458c384e8"
test "$(git -C "$archive_scratch/first" rev-parse HEAD)" = "126967e788dd32598dbf63c6974dee38640b2a04"
test "$(git -C "$archive_scratch/second" rev-parse HEAD)" = "150879adbd4c6903b98dae269e22161458c384e8"
mkdir "$archive_scratch/evidence"
printf 'Scratch worktrees: %s\n' "$archive_scratch"
```

Keep the printed scratch path and the variables in the same shell while following a package's instructions. Inspect its README, manifest, handoff, and command log before running anything. Use the documented working directory inside the corresponding original worktree. An old machine-specific absolute path is historical context: choose a fresh scratch or output location, record that substitution, and preserve the original source and import identities. Do not create a permanent `research/checkpoints` mirror in the canonical checkout.

## Locate the second-intake package

These paths are relative to the second original worktree. The current links lead to the preserved subject archive.

| Subject archive | Original package path |
| --- | --- |
| [Digit-sum records and first hits](../../research/orbit196/first-hit/digit-sum-records/) | `research/checkpoints/actual196-mass-records` |
| [Typed CNF decoding](../../research/automata/actual196-folded-dfa/typed-cnf-decoding/) | `research/checkpoints/actual196-native-cnf-decoder` |
| [Hit phase and physical width](../../research/digit-carry/carry-profiles/hit-phase-and-width/) | `research/checkpoints/canonical-hit-phase-width` |
| [High-tail sixth-column ports](../../research/orbit196/nongrowth-windows/high-tail-sixth-column/) | `research/checkpoints/decimal-high-tail-ports` |
| [Overflow parent mass](../../research/orbit196/first-palindrome/overflow-parent-mass/) | `research/checkpoints/decimal-parent-mass` |
| [Two-column prefix lifts](../../research/prefixes/cycle-anatomy/two-column-lift-obstructions/) | `research/checkpoints/decimal-prefix-two-column` |
| [Four-column 904 ancestry](../../research/orbit196/nongrowth-windows/four-column-904-ancestry/) | `research/checkpoints/decimal-u904-ancestry` |
| [History 011 and second-column constraints](../../research/orbit196/nongrowth-windows/history-011-second-column/) | `research/checkpoints/earlier011-second-column` |
| [Width-five guard entry](../../research/automata/actual196-folded-dfa/width-five-tail-entry/) | `research/checkpoints/literal196-guard-entry` |
| [Seam-228 flat realization and eight-band gaps](../../research/boundaries/seam228/flat-realization-and-eight-band-gaps/) | `research/checkpoints/n76-flat-completeness` |
| [Full parent recovery from nongrowing rows](../../research/digit-carry/nongrowth/full-parent-recovery/) | `research/checkpoints/nongrowing-nine-code` |
| [Odd overflow and middle bands](../../research/orbit196/first-palindrome/odd-overflow-middle/) | `research/checkpoints/odd-overflow-middle` |
| [Future-carry rounding](../../research/digit-carry/temporal-carry/future-carry-rounding/) | `research/checkpoints/ordinary-carry-rounding` |
| [Interior overflow obstructions](../../research/orbit196/first-palindrome/overflow-interior-obstructions/) | `research/checkpoints/overflow-interior-rank` |
| [Complete-centre rotation](../../research/periodic/cap-returns/complete-centre-rotation/) | `research/checkpoints/rec0-rotation` |
| [Stationary fourth-column returns](../../research/automata/stationary-triple/fourth-column-return-ports/) | `research/checkpoints/stationary-fourth-return` |
| [Synchronized W20/T240 spatial profiles](../../research/boundaries/w20-t240/synchronized-spatial-profiles/) | `research/checkpoints/w20-t240-spatial-seam` |
| [Common exits and width delay](../../research/dynamics/finite-return/common-exit-width-delay/) | `research/checkpoints/x07-shared-exit` |
| [Seed-eighteen image extensions](../../research/automata/actual196-folded-dfa/source-history/guarded-word-and-width-results/seed-eighteen-image/) | `research/checkpoints/seed18-image` |

For example, inspect the N76 package at its original source coordinates:

```sh
cd "$archive_scratch/second/research/checkpoints/n76-flat-completeness"
git rev-parse HEAD
git ls-files -- README.md src/P196/N76LiteralBridge audit pending
```

Its 36 original `.lean` source and audit files are stored as byte-identical `.lean.in` files in the subject archive. The original worktree retains their authentic filenames, including `src/P196/N76LiteralBridge/...`. That storage suffix prevents automatic active-source discovery; it is not a source rewrite. Other packages already use `.lean.in` or `.lean.txt` in the original snapshot. Follow their recorded filename-restoration or staging procedure only in scratch, keeping every source byte and original module coordinate fixed. Do not remove suffixes in the canonical archive or add archived modules to the active Lean or registry trees.

## Reproduce only the documented scope

Before a native command, bind the exact source bytes, module names, imports, working directory, toolchain, compiler, default official checker, shared libraries, standard-library inventory, environment, and resource limits that the package records. Hash the selected inputs and retain those observations with the new output. A version label or a new before/after directory listing alone does not establish that the official runtime matches the historical one. If a required object, provider, manifest, or runtime identity is absent, record the missing input and stop that stage rather than substituting another.

Decode a retained object or encoded source only when its complete bytes and expected identity are available. Keep the encoded original and verify the decoded identity. Use a new external output directory for each attempt. Do not overwrite historical logs, reuse an old result as the new result, or interpret a recorded command transcription as an object that was transferred.

Run the package's exact documented compile, default official kernel replay, and full imported-type/axiom-audit commands in their stated order, when those stages are present and their inputs are complete. Capture the full command and working directory, input hashes, stdout and stderr separately, actual exit status, duration, timeout and cleanup outcome, and output hashes. Record each stage independently. A completed compile does not imply a completed kernel replay or imported audit; an interrupted stage and a skipped later stage remain so. No universal build-all command is supplied because these packages have different providers and include intentionally unfinished continuations.

The [authoritative backlog](../OPEN_PROBLEMS.md#second-archival-intake-pending-formalizations-and-scope-boundaries) records the 19 packages' remaining obligations. Directory labels such as `pending/` can themselves be historical: preserve the later checked or superseded status only where the accompanying exact evidence supports it.

## Preserve the important scope distinctions

The existing [Seed18 context](../../research/automata/actual196-folded-dfa/source-history/guarded-word-and-width-results/seed-eighteen-image/README.original.md) stays in place, with 25 prior files and 57 extensions. The [numerals README](../../research/automata/actual196-folded-dfa/source-history/guarded-word-and-width-results/seed-eighteen-image/numerals/README.md) records Seed18Cover source and historical checks, but its Cover hypothesis remains unproved. Noninjective pruning does not preserve an original N-state bound, and edited formal histories are not automatically actual-196 trajectories. The [growth handoff](../../research/automata/actual196-folded-dfa/source-history/guarded-word-and-width-results/seed-eighteen-image/growth-handoff/README.md) preserves Scan/Edit command transcriptions without transferred objects; Cost, Loss, First, Mark, and Physical remain source-only.

The nine-file [free-odd continuation](../../research/orbit196/first-palindrome/odd-overflow-middle/free-odd/README.md) remains together under odd-overflow-middle. A secondary boundary navigation link refers to those same files and does not create a duplicate proof package. Its candidate JSON is not a verified witness. The separate [W20/T240 spatial-profile archive](../../research/boundaries/w20-t240/synchronized-spatial-profiles/README.md) retains the earlier 29-module/108-audit record separately from the later two modules and five individual audits; no aggregate rerun is inferred.

## Historical reproduction and current admission

A successful new reproduction establishes only the measured result for the exact selected original source, module, runtime, providers, and command. Changing an import, module path, source body, or verification environment creates a distinct current admission obligation. Preserve original author attribution, failed attempts, conditional assumptions, and superseded versions alongside any fresh observations.

Use the repository's [verification requirements](../VERIFICATION.md) for any proposed active admission. The archive migration and this guide do not add modules to the active canonical theorem set, supply current native verification, discharge pending assumptions, or resolve P196. Return to the [subject index](../../research/README.md) for navigation.

## Third fixed snapshot: incoming images and width returns

| Intake | Exact original commit | Preserved package |
| --- | --- | --- |
| Third concurrent archive intake | `72b7d1d4c83c3cc08d34b8b257ac35d5d54a450c` | [Incoming images and width returns](../../research/automata/actual196-folded-dfa/incoming-images-and-width-returns/README.md) |

This snapshot adds 41 files at original path `research/checkpoints/incoming-alias-196` after the second fixed snapshot `150879adbd4c6903b98dae269e22161458c384e8`. The [third intake ledger](../audit/concurrent_archive_intake_third.json) preserves every original/current path and identity. The earlier two worktree instructions remain unchanged; use a separate scratch worktree for this third package.

Run this setup from a clone that already contains the exact commit. A failed `cat-file` check means the required snapshot is missing: stop and obtain that exact snapshot through the maintained repository distribution. These commands create only the detached scratch worktree and an evidence directory; they do not compile, decode an object, run a checker, or modify the current checkout.

```sh
set -eu
incoming_repo=$(git rev-parse --show-toplevel)
incoming_scratch=$(mktemp -d "${TMPDIR:-/tmp}/p196-incoming-images.XXXXXX")
git -C "$incoming_repo" cat-file -e "72b7d1d4c83c3cc08d34b8b257ac35d5d54a450c^{commit}"
git -C "$incoming_repo" worktree add --detach "$incoming_scratch/original" "72b7d1d4c83c3cc08d34b8b257ac35d5d54a450c"
test "$(git -C "$incoming_scratch/original" rev-parse HEAD)" = "72b7d1d4c83c3cc08d34b8b257ac35d5d54a450c"
mkdir "$incoming_scratch/evidence"
printf 'Original incoming-image worktree: %s\n' "$incoming_scratch/original"
cd "$incoming_scratch/original/research/checkpoints/incoming-alias-196"
git ls-files -- README.md provenance.json '*.lean.in' '*.verified.log' attempts drafts
```

Read the preserved README and `provenance.json` before any native command. Their exact initial import context is commit `24312e308a8bac32b6d3105f1531c98e688690c3`; the additional provider is `P196.Direct196Inverse.NineCode` at `edf9b55d5405e7cf7af609579167fe8d2cad3f91`. The manifest fixes the 23 initial provider source/object identities and the additional NineCode source/object identities. The [current full-parent-recovery archive](../../research/digit-carry/nongrowth/full-parent-recovery/README.md) is a related reading location, not an interchangeable provider. Preserve the immutable original NineCode URL and exact provider selection.

The original README specifies Lean 4.19.0 and official lean4checker commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`. Match the compiler, default checker, shared libraries, standard-library inventory, source and provider objects before relying on those historical commands. A release label alone is insufficient. Missing provider bytes or runtime provenance remain explicit missing inputs; creating this worktree does not supply or verify them.

Preserve all 17 `.lean.in` snapshots, including audit drivers and superseded attempts, at their original bytes. For the five historically checked top-level modules only, follow the original README's separate build-directory staging, removing only the final `.in` in scratch and preserving basename imports and namespace `Fusion196.Incoming`. Keep the recorded initial imports and additional provider as distinct, exact `LEAN_PATH` roots. Do not restore active extensions in the canonical subject archive, add compatibility directories, or compile every draft as though it were accepted.

The four retained `.olean.xz.b64` files are opaque transport originals in this migration. Any later authorized decoding must retain the encoded source and authenticate the decoded object against the original manifest before import. WidthReturn has a recorded object hash and saved audit, but no packaged compressed object. Its absence is not repaired by an old log or an object from another identity.

Record each fresh compile, default official replay and imported-type/axiom audit separately, with complete stdout/stderr, exit status, duration, timeout/cleanup outcome and exact input/output identities. The saved five checked reports describe 46 endpoints under their original assumptions; they are not current aggregate execution. ExactSurviving attempt 03 has no exit status or output object even though attempt 04 later passed with identical source bytes. LocalWindows failed compilation, so its replay/audit were not run; GrowthWindows is uncompiled and imports that failed draft.

The remaining mathematical requirement is an actual family satisfying `Pass` and preserved through every physical next-width return from the literal seed. Neither `pass_iff` nor the first width-four `[6,13]` observation supplies that witness. See the [third-intake backlog](../OPEN_PROBLEMS.md#third-archival-intake-incoming-images-and-width-returns). Successful reproduction at an original identity and active admission after an import/module/runtime change remain separate obligations.

## Fourth fixed snapshot: quotients, carry histories and archival inputs

The [fourth intake ledger](../audit/concurrent_archive_intake_fourth.json) binds the exact original interval `72b7d1d4c83c3cc08d34b8b257ac35d5d54a450c` → `f1b4a71199e0b129f55063ba8f2d27b4df8ba6d6`, every raw change, its current subject placement or retained-ancestry disposition, and the canonical tool compositions. All earlier instructions remain unchanged.

Inspect the exact original commit in a separate detached scratch worktree before using its relative paths or historical commands. First require `git cat-file -e f1b4a71199e0b129f55063ba8f2d27b4df8ba6d6^{commit}` and verify the scratch worktree's HEAD equals that complete commit. Original prefixes and provider identities are listed in the ledger and literal documents. Missing inputs remain missing; a relocated file, old successful log or claimed runtime label is not an interchangeable object/provider. Do not execute archive members or treat uncompiled drafts as accepted code.

The exact R627 validator verifies known transport wrappers and their separately retained original sidecars before applying the unchanged original digest, command, module, dependency and endpoint checks. The archival Lean classifier maps only its named N76 packet to the already accepted inert `.lean.in` subject paths, verifies the independent original receipt and provider universe, and cannot satisfy active registry imports. Their focused source suites are `python3 -m unittest discover -s tools -p 'test_audit_r627_checkpoint.py' -v` and `python3 -m unittest discover -s tools -p 'test_catalog_archived_lean.py' -v`; these commands are prepared, not run here. Whole canonical discovery and repository catalog/reference gates remain separate requirements.

The nine full-gauge pieces remain opaque original Git blobs. Their reported combined archive length/hash is a historical publisher expectation, not a new decoded/member inspection. The T72 checkpoint's unavailable packaged object and failed or interrupted checker attempts remain explicit. Original generated catalog/audit snapshots are recoverable through the preserved original Git ancestry; regenerate current outputs with the current canonical tools instead of copying those old results.

Use the [current subject index](../../research/README.md#fourth-fixed-archival-intake) and [authoritative backlog](../OPEN_PROBLEMS.md#fourth-archival-intake-quotients-carry-histories-and-archival-inputs). No new mathematical claim, current proof acceptance or resource-policy change is supplied by this physical intake.

## Fifth fixed snapshot: earlier histories and upper-eighteen families

The [fifth intake ledger](../audit/concurrent_archive_intake_fifth.json) selects f1b4a71199e0b129f55063ba8f2d27b4df8ba6d6 → 5be4e22a9ecc94a87535ce7be5c8fc768266fdb5. Inspect that exact original commit in a separate detached scratch worktree before relying on its relative paths or historical commands. Require git cat-file -e 5be4e22a9ecc94a87535ce7be5c8fc768266fdb5^{commit} and check the scratch HEAD equals the full selected commit. A relocated filename does not establish a missing original object, provider, terminal result or native pass.

The current R627 validator checks all three current transport wrappers and their exact original sidecars explicitly, including the complete checksum inventory. Its canonical named-dispatch adapter preserves the original payload, command, source/object and endpoint predicates. The archive classifier retains the fixed N76, earlier100, earlier010, mandatory-field and terminal-tail receipt domains, roles and import closures. Its two historical provider source pins resolve to exact retained copies; an independently changed active Foundation is not substituted for an old provider.

Prepared focused commands are python3 -m unittest discover -s tools -p 'test_audit_r627_checkpoint.py' -v and python3 -m unittest discover -s tools -p 'test_catalog_archived_lean*.py' -v. They have not run here. Their 36 literal method declarations and the two added Python files do not establish the actual full test collection. The existing catalog/reference and final physical-map gates still require the eventual current snapshot.

All 1,520 text paths have complete whole-body custody. The 59 opaque binary or compressed files retain exact original Git identities, sizes and modes, without a new decoded-member or native claim. Original report relocations already represented in the canonical tree reuse those exact canonical bodies. Original generated and preservation snapshots remain in the preserved Git ancestry; regenerate current outputs with current tools instead of installing historical generated files.

See the [current subject index](../../research/README.md#fifth-fixed-archival-intake) and [authoritative backlog](../OPEN_PROBLEMS.md#fifth-archival-intake-earlier-histories-and-upper-eighteen-families). The separate one-leaf Lake resource experiment is not part of this intake.

## Checkpoint twelve: inward carry and finite-rank original evidence

Use the exact origin maps in the [inward carry archive](../../research/obstructions/eight-bulk/inward-alternating-carry/README.md) and [finite-rank archive](../../research/obstructions/eight-bulk/finite-rank-parent-families/README.md) to recover the fixed 226 original paths at checkpoint commit 3cc04ccf5851c6bab6f65c85c489944edc555419 and its six selected terminal parents. The complete original text bodies, internal bundle paths, failed variants and status records are unchanged. Historical imported providers and runtime object identities remain attached to those original runs; the different current foundation cannot substitute for them. The 32 inherited NeutralNineCap entries and unexpanded DepthChainProduction subtree are not a runnable project closure. No current build, kernel replay, audit or mathematical acceptance is claimed.
