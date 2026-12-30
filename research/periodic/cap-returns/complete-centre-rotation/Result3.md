> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result3.md).

# Two tiles per eight additions suffice

**Checked, off-build.** Continuation of d5beff0cc261ec37204daf58be284b24959fdc99.

Rec0Rotation.two_shield proves the actual RawShield 2 8 for every bounded
central list. For all i from zero through eight it keeps the complete cap,
one complete tile and a further initial segment of length 20−2i at
reference reserve two. The guard uses the existing PrefixStep theorem
with both possible inlets. The insertion theorem supplies larger reserves.

Rec0Rotation.edge_two_iff allows independent bounded source and arbitrary
target and gain. Rec0Rotation.t240_two_iff reduces the original rec0
T240 existence problem to a Chain 2 30 with a primitive starting centre.
The original 240-step raw return disappears from the right-hand side.
Rec0Rotation.two_seed shows actual all-time safety at every initial
reserve q≥2 from any Chain 2 30, with or without primitive source.

This short guard makes no claim of RawShield 2 240. Actual protection
continues because all eight-step links restore the reserve for the next
edge. No satisfying chain or claim about the specific seed 196 is supplied.

Starting from the preceding imports, materialize the new .lean.in files
in a working copy. Each successful compiler command had empty output.

```sh
export LEAN_PATH=.:../../../lean/.lake/build/lib/lean
lean -DwarningAsError=true -o Two.olean Two.lean
lean -DwarningAsError=true -o Safety.olean Safety.lean
lean4checker Two Safety
lean -DwarningAsError=true Audit3.lean
```

Verify3.log records exact source, object and audit hashes, official
same-object replay and full imported axiom checks for twelve endpoints.
The union is propext, Classical.choice and Quot.sound. The two new
objects, compiler inputs and outputs are in evidence3.tar.zst.
