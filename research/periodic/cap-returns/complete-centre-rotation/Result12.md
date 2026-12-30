> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result12.md).

# Counting shortest rec0 profiles up to an 80-step shift

For a global minimum define m = floor(|F 1|/2). The new inequality is

    3 m ≤ 24704^60 + 2 · 24704^20.

Write orbitHalf for the floor of the right hand side divided by three.
The complete unrestricted rec0 target

    ∃ D, wordIter 240 (template 0 240 D) = template 0 243 D

is equivalent both to seek orbitHalf halfTest = true and to existence
of a reduced packet path of length parameter at most 2·orbitHalf + 1.
See t240_orbit_bound_iff and t240_packet_bound_iff. The inequality
299·orbitHalf < 100·W20Spatial.reducedCapacity is machine checked.

## Proof

Turn.lean transports an arbitrary complete cycle by 80 steps, stays at
the same minimal length, and identifies the resulting profile with an
80-step cyclic shift. Thus depth_unique from checkpoint 11 applies
even between different rotations. If two distinct rotations coincide
at a given depth, their common profile is fixed under one lap.

Blocks.lean uses the actual W20Spatial.digit4_lt and digit4_inj from
[the physical branch](https://github.com/taco-jpg/p196-algorithm/blob/f49f879c8e395caadc756057b6711c172fb2c9c2/research/checkpoints/w20-t240-spatial-seam/W20Spatial/Compact.lean.in).
For a fixed profile twenty consecutive ranks suffice. The proof includes
the block spanning times 238, 239, 0 and 1. Good and SingleOK follow from
the complete cycle via profile_good and W20Spatial.Realization.orbit_single.
No scalar-tail hypothesis or Trace predicate is required.

Count.lean injects the three labels at each of the m depths into one
ordinary rank space and two copies of the smaller fixed-profile space.
A fixed profile uses its ordinary code once and the auxiliary codes
twice. Every other profile uses three different ordinary codes. The
final inequality applies the repository's fin_injective_le.

This bounds a minimal length. It does not promise to preserve a selected
prefix, length parity or the identity of the seed. There is no witness
and no exhaustive result here. The bound remains impractical and gives
no verdict on the orbit of 196.

## Verification

Use the imports of Result10.md and Result11.md plus the W20Spatial
sources above. Verify12.log records the specific reused objects.
Remove the final .in suffix in the isolated source directory.

```sh
export LEAN_PATH=.:../../decimal-physical/provider-rec:../../decimal-physical/build:../../decimal-deep-prefix/lib
for m in Turn Blocks Count OrbitBound
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for m in Turn Blocks Count OrbitBound
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker "$m"
done
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true Audit12.lean
```

All four first submissions passed. Archive evidence12.tar.zst, SHA-256
14d18d2a1f315fc4af2ce83f702d9e3a5fa848e29836ece223353a4afaa01c46,
contains the four accepted objects, source and empty compiler logs
39–42. The audit includes twenty-two imported endpoint types and axiom
reports. Dependencies are drawn from propext, Classical.choice and
Quot.sound. All sources stay outside the active build.
