> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result4.md).

# One-tile physical lift and cap-free centre recurrence

**Checked, off-build.** This resolves the previously pending Cycle.lean
invocation from staging snapshot 6f7eecacc556f5f0d5d58c5d02c60e9a8dc195bb.
Both original checks completed. No retry of either source was needed.

Let W be the literal phase-zero tile. To compute R(C), start with W,
then C, then reverse W. At phases i=0 through 7 normalize that list
with the known phase low carry, append the phase marker to the normalized
digits, and sum reflected digit pairs. Keep the whole resulting list.
Rec0Rotation.run_aligned proves that at every phase this gives the
actual interior at every positive input reserve, with exactly the
correct carry entering the high cap. It reuses the previous two-tile
guard. The partial tile absorbs either possible inward carry.

Write H(k,X) for k paired copies of W enclosing X. The new complete
criterion is the existence of lists F0 through F30 satisfying F30=F0
and exactly thirty equalities

    R(Fj) = H(1+delta(j),F(j+1))

where delta is one at j=0,10,20 and zero elsewhere.
Rec0Rotation.t240_inner_iff proves equivalence to existence of the
original rec0 T240 raw return at reserve 240. Neither a primitive
hypothesis nor a coefficient-bound or symmetry hypothesis is needed
on the right. Every target obtains its bounds and symmetry from the
physical output, including F0 via the real closing edge.

Rec0Rotation.cycle_exact and cycle_seed prove respectively the literal
return and positive ordinary all-time safety of F0 at **every reserve
q≥1**, including one. one_safe uses an odd coefficient in the successor
cap rather than assuming that every intermediate time retains a full
tile. There is no claim of RawShield 1 240. No actual satisfying lists or
verdict on 196 are supplied.

Use the preceding imports. As before, materialize .lean.in files without
the .in suffix in a separate working directory. Both successful compiles
had empty stdout and stderr. The checker was run at reduced CPU priority
during shared-host contention.

```sh
export LEAN_PATH=.:../../../lean/.lake/build/lib/lean
lean -DwarningAsError=true -o Inner.olean Inner.lean
lean -DwarningAsError=true -o Cycle.olean Cycle.lean
nice -n 10 lean4checker Inner Cycle
nice -n 10 lean -DwarningAsError=true Audit4.lean
```

Verify4.log provides exact hashes and all 15 imported theorem types
and axiom sets. Only propext, Classical.choice and Quot.sound occur.
evidence4.tar.zst retains both original compiler input and object pairs
and their logs. This is separate from any active-tree acceptance.
