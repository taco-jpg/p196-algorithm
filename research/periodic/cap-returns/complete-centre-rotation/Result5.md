> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result5.md).

# Single-centre test for rec0 T240

**Checked, off-build.** Start at the shortest phase F1. The executable
Rec0Rotation.trial processes precisely 29 linked eight-step transitions
and closes with a full equality from F30=F0 back to F1. At each earlier
edge the candidate is extracted from the image and rewrapped for an
equality comparison with that entire image. Truncated underflow cannot
silently pass. All phases use the actual checked inner arithmetic.

Rec0Rotation.t240_trial_iff says that some C passes this Boolean test
if and only if the complete original rec0 return from 240 to 243 tiles
has a solution. This is an existence equivalence. The initial centre in
the original presentation may differ from the recovered shortest centre.
The input needs no separate bounds or symmetry test, since both are exact
consequences of any successful trial.

Rec0Rotation.trial_seed gives the ordinary all-time conclusion directly
on the input list C at any positive reserve. It uses any_cut_safe to
protect the initial trajectory from F1 to the longer F0 at the last cut,
then the previously proved all-time result. No successful C has been
found. No palindrome question about the particular seed 196 is resolved.

Use all preceding imports. Materialize the two new .lean.in files and
the audit by removing the .in suffix. With Lean 4.19.0 and the same
official checker the exact commands were

```sh
export LEAN_PATH=.:../../../lean/.lake/build/lib/lean
nice -n 10 lean -j1 -DwarningAsError=true -o Trial.olean Trial.lean
nice -n 10 lean -j1 -DwarningAsError=true -o ShortSeed.olean ShortSeed.lean
nice -n 10 lean4checker Trial ShortSeed
nice -n 10 lean -j1 -DwarningAsError=true Audit5.lean
```

Verify5.log records the nine imported theorem types, exact hashes and
standard axiom sets. The two accepted compile logs were empty. Archive
evidence5.tar.zst also preserves the first failed Trial source and the
diagnostic. Removing the invalid rewrite at line 52 sufficed.
