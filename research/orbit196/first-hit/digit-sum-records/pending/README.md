> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/actual196-mass-records/pending/README.md).

# Renewal proof handoff

Work on this branch stopped at owner direction. The last checked checkpoint is [d7bfc701a131dd13fbab35fa907f497ecd081482](https://github.com/taco-jpg/p196-algorithm/tree/d7bfc701a131dd13fbab35fa907f497ecd081482/research/checkpoints/actual196-mass-records). The active research reservation is [#505 comment 8173854941](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173854941) on draft PR #517. This task is now released for native continuation. The private workspace handle was unavailable on resumption. No new agent registration or private task mutation was made.

## Verified

* [Twin](../P196/MassRecords/Twin.lean.txt), [strict compile, checker replay and audit](../logs/Twin-02). The two-cell phase cover survives every width-preserving edge. Every covered row has a high column. Commit 3e7916e95a87f46fbbf19a64804079a86e5b7d98.
* [Shift](../P196/MassRecords/Shift.lean.txt), [strict compile, checker replay and audit](../logs/Shift-01). On growth, a physical source triple fixes two shifted children given the two exterior bits. The Reset test on a growing source guarantees a new Cover. Commit d7bfc701a131dd13fbab35fa907f497ecd081482. Both modules use at most propext and Quot.sound.
* The earlier [PostHit clock](../P196/MassRecords/PostHit.lean.txt) passed [all three stages](../logs/PostHit-01) at a1424466dddd400f23fc82839b5a4a04764338b6. Its standard axiom union is propext, Classical.choice and Quot.sound.

## Unchecked

The two OrbitCover files in this directory are proposed Lean source and audit, outside the build. The first version failed to rewrite a partially applied nextColumns at two sites and reported unknown constant Nat.le_induction. This saved revision uses function extensionality and induction on an additive offset. The queued retry was interrupted at owner request with exit 130. There is no success receipt. None of the declarations in this draft should be cited as checked.

For a future authorized continuation, place OrbitCover.lean under P196/MassRecords and OrbitCoverAudit.lean at the scratch root after restoring the verified dependencies. The intended commands are

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/MassRecords/OrbitCover.olean P196/MassRecords/OrbitCover.lean
lean4checker P196.MassRecords.OrbitCover
lean -D Elab.async=false -D warningAsError=true -j1 OrbitCoverAudit.lean
```

First finish the literal 98 to 99 seed and the induction from ReturnsFrom 99 through the previously verified mass criterion. The mathematical gap even if the draft checks is the supply of a successful launch triple per required phase at every later covered growing source on the actual 196 orbit. No regenerative supplier for all those returns, proof of P196 or counterexample has been obtained.
