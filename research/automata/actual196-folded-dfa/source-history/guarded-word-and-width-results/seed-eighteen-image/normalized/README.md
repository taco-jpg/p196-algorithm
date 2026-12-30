> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/seed18-image/normalized/README.md).

# Three additional states suffice for a reachable collision on 18

**Decimal P196 remains open.** This extends the verified guard checkpoint b87abfefb06a12bb51e30252ce2343573190a677 and completes two drafts preserved at 9238ba72af8edf96115d7f69fc5ec275f4b6678b.

* Seed18Prune proves that every physical folded output avoids the entire initial **pair** prefix [7,18]. The seed has pairs [7] and centre 18. The function prune adds a new start, a state after 7 and a rejecting sink to any DFA. The theorem prune_iff describes its exact language on arbitrary words. The theorem prune_image_iff preserves every physical successor decision. Closure, safety and seed acceptance transfer.
* Seed18Plus proves normalize_plus_three at the original Boolean checker. Given any passing N-state table and witnesses, there is a passing (N+3)-state table with all 19 valid letters noninjective. The states reached by [7] and [7,18] disagree at centre 18 and merge after a further 18. The old result Fusion196.Loops.forced_collisions supplies 0 through 17 unchanged. This construction gives no collision guarantee on the original N-state table.

All nine public theorem checks passed. The initial Prune timeout is preserved. The first Plus attempt failed on a missing Bool name. A second launch left a source snapshot identical to the third, with no object or completion record across the interruption. Only the third launch is counted as a success.

## Verification

Copy the two .lean.in sources and their audit scripts here to .lean names in a scratch directory. Use Lean 4.19.0 at 6caaee842e94 and lean4checker e11f65c651edd58d68ba260015d2bfde5102cd7f. Use the exact prior Seed18 modules in this checkpoint and the main imports pinned by imports.json. Set LEAN_PATH to include the scratch directory and the dependency roots. For each module M in the order above, run

```sh
lean -j1 -o "$M.olean" "$M.lean"
lean4checker -v "$M"
lean -j1 "${M}Audit.lean"
```

The corresponding receipts preserve the commands, exact source and object digests, outputs, timings and earlier failed variants. Each replay and subsequent imported axiom check used the unchanged compiled object. Only propext, Classical.choice and Quot.sound occur. Decode each supplied object with Base64 followed by XZ decompression to recover its bytes. The files stay outside the active build. Canonical integration and full repository verification remain separate.
