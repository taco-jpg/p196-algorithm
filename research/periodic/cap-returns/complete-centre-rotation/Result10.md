> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result10.md).

# A finite packet certificate for arbitrary rec0 T240 returns

At length n the submitted data are n+1 packets of 120 symbols each,
with symbol values 0 through 159. The full centre and interior columns
are decoded. They are not supplied separately.

* packetB checks each consecutive pair of profiles, decodes the centre
  at time 8, runs the complete single-centre trial and checks that all
  n+1 packets agree with re-encoding that actual trial. The comparison
  includes both endpoints even at n=0. No scalar-tail or terminating
  predicate is assumed.
* packet_exact and packet_unique give existence and uniqueness of a
  passing packet array for each passing centre. The local test alone
  makes no acceptance claim. packet_seed proves one positive, ordinary
  all-time decimal certificate per positive reserve and reads the
  reconstructed symbols on this one actual trajectory at all times.
  Its seed is based at the recovered F0.
* shortest_separated proves that any globally shortest passing trial
  has pairwise distinct profile codes at 0 ≤ u < floor(n/2). Otherwise
  deletion yields a strictly shorter passing input. This is a condition
  on the first half only. The decoded path still includes n+1 vertices.
* t240_packet_iff preserves the complete raw return existence question.
  Its other side asks for n ≤ 2·160^120+1 and an array with reducedB
  true. In addition to packetB this tests distinctness on the indicated
  first half, and retains a fixed point or the one canonical start per
  genuine three-cycle. The proof first takes a shortest solution and
  then rotates it without changing its length.

Neither a concrete passing array, nor an exhaustion of this large finite
domain, nor a statement about the trajectory of 196 is supplied.

## Sources and verification

Use Result8.md and Result9.md. The earlier column proof and the physical
team's OrbitLink evolved independently during a coordination outage.
This checkpoint uses the [checked OrbitLink and OrbitRead](https://github.com/taco-jpg/p196-algorithm/tree/ca60e72515873e88d2861f9e9a0ff36a659d3fc0/research/checkpoints/w20-t240-spatial-seam)
directly for packet_local and packet_seed. The list decoder readback
and readback_exact come from Column. The same earlier W20 Packet
provider uses SHA-256
04491703c3ad17b43bed633f6f1ed28ea0f52c9479c760a1ee43135289761594.
Verify10.log records the exact object hashes, checker and toolchain.
The provider-rec root is the previous combined P196 root extended by
the four CarryCut dependencies in the physical team's instructions.

Materialize the .lean.in files without the last suffix. From the
isolated source directory the successful commands were

```sh
export LEAN_PATH=.:../../decimal-physical/provider-rec:../../decimal-physical/build:../../decimal-deep-prefix/lib
for m in Packets ReducedPath
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for m in Packets ReducedPath
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker "$m"
done
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true Audit10.lean
```

The nineteen endpoint type and axiom reports are in Verify10.log.
Archive evidence10.tar.zst, SHA-256
e1bcb9e9dcd11024fa9c12e9a4fdad713cf5293ab0bb1f0d7aeecd7bf8b24104,
includes the final objects and source/log pairs 31–33. The first
version compiled before integration of OrbitRead and is preserved
as compile-only. Versions 32 and 33 passed the full local checks.
All three compiler logs were empty.
