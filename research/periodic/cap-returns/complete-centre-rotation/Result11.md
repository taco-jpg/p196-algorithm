> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result11.md).

# Splicing two arbitrary complete rec0 returns

Take any two InnerCycles F and G and cuts u ≤ |F1| and 2v+2 ≤ |G1|.
Suppose profile F u = profile G v at all 240 times. In row j, retain
the outside strips of F j of width offset j + u at each end, and the
middle of G j after stripping offset j + v from each end. The two
inputs can have different lengths, unrelated middles and different
midpoint parities.

Rec0Rotation.interchange proves that these thirty new rows give an
actual InnerCycle. Its shortest row H1 satisfies

    |H1| + 2v = |G1| + 2u.

The common cuts match both incoming carries. The middle normalization
therefore leaves exactly the carry required by F's final strip. On each
growing step the one recorded digit transfers across the appropriate
boundary. Paired addition and the whole-tile removals commute with this
splice. splice_trial expresses this directly for two passing lists.

The new consequence across different solutions is depth_minimum. If
G1 is globally shortest among passing trials, a matching profile in
any F must occur at u ≥ v, since u < v gives a shorter passing list.
If both cycles are globally shortest, depth_unique gives u=v for any
matching profiles on the two first halves. This includes comparisons
between different rotations. Equality is not ruled out at equal depth.

These are conditional constructions and restrictions. No passing
trial, no exhaustion of the finite criterion and no resolution of the
trajectory of 196 is supplied.

## Verification

Use Result10.md with the same checked imports and versions. Materialize
Splice, Crossing, Interchange and Audit11 without their final .in suffix.

```sh
export LEAN_PATH=.:../../decimal-physical/provider-rec:../../decimal-physical/build:../../decimal-deep-prefix/lib
for m in Splice Crossing Interchange
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for m in Splice Crossing Interchange
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker "$m"
done
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true Audit11.lean
```

Verify11.log includes same-object replay and all seventeen imported
type and axiom reports. Archive evidence11.tar.zst, SHA-256
98b0491a353dbd35ec43b9d97cb1b907873edc97c31981161ec3c0e435398e92,
retains attempts 34–38 and the accepted objects. In 34 an associativity
rewrite matched the outer append before the intended frame, fixed in
35. In 36 one empty append remained, closed in 37. The final module
compiled in 38. The successful compiler logs were empty.
