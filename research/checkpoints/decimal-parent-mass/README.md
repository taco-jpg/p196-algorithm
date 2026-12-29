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
