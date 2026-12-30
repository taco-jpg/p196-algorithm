> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/decimal-fam5-inverse/evidence/third/PROVISIONAL.md).

# Provisional signed filter

This intermediate checkpoint preserves three source inputs during sustained shared computer load. The verified orbit, mass and carry-count results in [the previous checkpoint](https://github.com/taco-jpg/p196-algorithm/commit/23d5439fb33ff6806f7a0ef0079351479649a312) are unchanged.

* FamGap passed the initial Lean build. The imported three statements are Spaced.gap_bound, Spaced.deviation_eq and odd_fold_alt. No replay of this new module has yet been recorded.
* FamOdd attempts a necessary lower bound on the number of even gaps and a residue on six preceding signed carry observations. The first Lean invocation is still outstanding at this snapshot. It is **unverified**.
* The two imported signed-arithmetic modules are pinned to [the exact provider publication](https://github.com/taco-jpg/p196-algorithm/tree/bb4bb170ed3594390646eb7fd36839dc8b67f94e/research/checkpoints/canonical-alternating-121). Every provider source and object SHA-256 was compared with its manifest. The same-base support objects are isolated from the fourth-ancestor mass build.

Attempted in a private work directory after restoring unchanged .lean.txt snapshots to their .lean filenames, with the provider and previously checked FamSpacing closure available in LEAN_PATH, using Lean 4.19.0.

```sh
lean --trust=0 -j1 -DElab.async=false -o "$LEAN_PATH/FamGap.olean" FamGap.lean
lean --trust=0 -j1 -DElab.async=false -o "$LEAN_PATH/FamOdd.olean" FamOdd.lean
```

This snapshot is outside the active registry and the reproduction script for the two earlier results. The decimal problem and the single residual family remain open.
