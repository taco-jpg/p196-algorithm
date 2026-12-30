> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result9.md).

# Reconstruct all columns of an arbitrary rec0 centre

For every actual InnerCycle F and every u < length(F 1),
Rec0Rotation.profile_link gives a W20Spatial.Link from profile F u to
profile F (u+1), with the true spatialColumn F u as label. Every time
index is present, including 239 → 0. No W20 scalar tail, fixed middle,
or left or right endpoint predicate is assumed.

The proof matches the two carries and the delayed digit against the
existing Emit and Bind relations. On moving steps the delayed digit is
the normalized low digit. On growing steps with a stationary low cut
it is the opposing high digit. The final step of an epoch uses an
explicit frame calculation. In particular the time-239 case uses
F 30 = F 0 itself.

Rec0Rotation.profile_decodes applies W20Spatial.labelled_iff to obtain
both the Boolean adjacency test and exact reconstructed column.
Rec0Rotation.readback_exact then obtains the entire actual shortest
list F 1 from time 8 in those columns, even at length zero. This is a
necessary interior condition and an exact decoder on genuine cycles.
Arbitrary adjacent profiles need not define a closed physical cycle.
No passing list or P196 verdict is supplied.

## Verification

Use the preceding materialized sources through Result6a.md and the
[checked W20Spatial.Inverse provider](https://github.com/taco-jpg/p196-algorithm/tree/435551c7777baf5af566a9f9c1f3a3ebc0436f27/research/checkpoints/w20-t240-spatial-seam).
Its source SHA-256 is
7ba50e61c82be36f02d6b2bcc6e4943aef572fb80cada59cfbeb0e772993d53b.
The shared P196 object root and toolchain are those of Result6a.md.
Remove the final .in suffix from Cell, Column and Audit9.

```sh
export LEAN_PATH=.:../obj:../../decimal-physical/build
for m in Cell Column
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for m in Cell Column
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker "$m"
done
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true Audit9.lean
```

Verify9.log contains all fifteen imported type and axiom reports, the
exact hashes and the two replay receipts. The complete audit exit
marker and archive survived a host disconnect and were checked on
reconnection. Archive evidence9.tar.zst, SHA-256
a36aaafb0282680ba2a4fa7b63715b12b7ab966afc83405b663f74dd3b5775dd,
retains the exact compiled objects and attempts 27–30. Attempts 27
and 28 record the two intermediate rewrites of the mirrored index.
29 closes the remaining definitional equality. 30 checks Column.
The accepted compile logs are empty.
