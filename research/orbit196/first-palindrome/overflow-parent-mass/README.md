> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/decimal-parent-mass/README.md).

# Digit sum of the physical parent at a possible overflow hit

This is a checked research checkpoint for issue #505. It is outside the active Lean tree and leaves Decimal196 open. The base is `24312e308a8bac32b6d3105f1531c98e688690c3`. Repository-wide intake, the catalog and build gates are separate.

## Physical counts

Take canonical p at n and d at step n of the same width L, and the full `CarryPartition.Profile (columnSum p L) d L` from [#511](https://github.com/taco-jpg/p196-algorithm/pull/511). Write P for the digit sum of n, H for the number of fives of d, and N, Z, X for the counts of 9, 0 and 10 in the **pair-sum word of p**. All counts include both reflected positions.

* `column_cost` partitions the incoming carries into columns producing a six and columns of coefficient nine. Among the columns whose output pair sum is zero, the parent coefficient is 0, 9 or 10.
* `physical_counts` gives outgoing carry count H + N and width L = 2H + N + Z + X.
* `parent_laws` proves **2P = 20H + 9N**, **2P + 9(Z+X) = 9L + 2H**, and N even. Thus the lower endpoint is attained exactly when N vanishes, while the upper endpoint is attained exactly when both Z and X vanish.

The namespace is `P196.Direct196Overflow.ParentMass`. [Source](P196/Direct196Overflow/ParentMass.lean.txt) and [imported declarations and axioms](logs/ParentMass-02/audit.log) preserve the exact statement. The first failed tactic attempt is in [ParentMass-01](logs/ParentMass-01). The proof uses the unchanged [#526](https://github.com/taco-jpg/p196-algorithm/commit/040154817dc83a3d8d1bab8aac8eced7cdca7fe3) `MaskPopulation` object and its [#511](https://github.com/taco-jpg/p196-algorithm/commit/6f1f09910515d74116577088beb8ae2c4bbd231b) providers `CarryPartition` and `StrideCounts`. The Foundation object begins a36f2faf. No provider was recompiled or replayed.

## Verification and reuse

The successful [ParentMass-02](logs/ParentMass-02) directory records exact arguments, working directory, environment, times, exit codes, hashes and complete logs. The same compiled object was passed to the default lean4checker and the subsequent imported audit. All three stages exited zero. Each endpoint uses only propext, Classical.choice and Quot.sound. The file with suffix `.olean.xz` is an XZ transport of the original object. The corresponding decompressed SHA-256 is in the run's `sha256.json`.

Use the existing Lean 4.19.0 and lean4checker and the exact providers from the cited commits. Strip the final .txt suffix from each source and audit in an isolated root, preserving module paths. Set LEAN_PATH to that root and put the pinned Lean bin directory first on PATH. These are the commands for ParentMass.

```sh
lean -D Elab.async=false -D warningAsError=true -j1 -o P196/Direct196Overflow/ParentMass.olean P196/Direct196Overflow/ParentMass.lean
lean4checker P196.Direct196Overflow.ParentMass
lean -D Elab.async=false -D warningAsError=true -j1 ParentMassAudit.lean
```

## Scalar elimination on the original 196 orbit

Let P, D and T be the ordinary digit sums at s, s+1 and s+2. Write W for the decimal width at s. The new [ParentFilter](P196/Direct196Overflow/ParentFilter.lean.txt) uses the original 196 orbit at every natural s.

* `actual196_deficits` applies both exact parent laws to arbitrary canonical witnesses at s and s+1 under 11T = 4D and the original Clear scan. Width equality and the previous carry are derived internally.
* `Feasible P D W` means that some natural H,K satisfy D = 11H, P = 10H + 9K, H + K ≤ floor(W/2), and H is even when W is even. Here K counts pairs of coefficient nines. `actual196_feasible` proves necessity for the exceptional arm.
* `feasible_bounds` gives 10D ≤ 11P ≤ 99 floor(W/2) + D and P ≤ 10 floor(W/2), with an extra unit of loss when W is 2 modulo 4. A strict lower inequality has gap at least 99.
* `actual196_outside` proves that if Feasible fails, the row at s+2 is a palindrome exactly when T = 2D. `actual196_large_parent` gives the same equivalence whenever P > 10 floor(W/2). Both are local and need no prior nonhit history.

The original [failed import](logs/ParentFilter-01) and [successful evidence](logs/ParentFilter-02) include exact commands. Use the same three invocations above with ParentFilter in place of ParentMass, after importing the original ParentMass object and the checked [#517](https://github.com/taco-jpg/p196-algorithm/commit/d1d4d41a4dc9ad45354ccc0fb0168f4b6eb0970f) Ratio and Windows, [#521](https://github.com/taco-jpg/p196-algorithm/commit/1b1ab0a81b18da773300dfebfc8fc62e134833f5) BinaryFrontier and its earlier dependencies. The compile, replay and [six-declaration audit](logs/ParentFilter-02/audit.log) exited zero using only the standard allowed axioms. The earlier draft directory is historical.
