> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result6a.md).

# Synchronized deletion for a complete rec0 T240 return

The hypothesis is the full InnerCycle from Result4.md. No regular
middle or periodic tail condition is imposed. For 0 ≤ j < 30 and
0 ≤ i < 8, the row t = 8j+i is run (F j) i. Each candidate cut u
is at the depth

    20 + 2*((j+9)%10) + (i+3)/4 + u

using natural division. At each row record the two incoming carries
at the cut and its reflection. Also record the normalized low digit
at the cut when i=0,4, the normalized reflected digit when i=2,6, and
zero on odd rows. This is a Good profile for W20Spatial.Code.
The only external spatial input used here is the profile type and
its validity predicate. No spatial extension property is assumed.

Rec0Rotation.shorten_cycle proves that equal profiles at u<v with
2v+2 ≤ length(F 1) give an actual closed InnerCycle. The new F 1 has
length exactly length(F 1) − 2(v−u). The deletion removes [a,b) and
[length−b,length−a) in paired rows. At growing steps a matched digit
lets precisely one endpoint shift. The cut at step eight is the next
centre's cut plus 20 times the number of whole tiles removed at this
edge. This accounts for each of the three net gains. The computation
therefore closes literally after 240 rows.

This result is conditional on the two matching cuts. No passing centre,
negative search verdict or claim about the orbit of 196 is supplied.

## Verification

Use the nine preceding local proof modules, Lean 4.19.0, main
24312e308a8bac32b6d3105f1531c98e688690c3 and the pinned lean4checker
e11f65c651edd58d68ba260015d2bfde5102cd7f. Materialize the new .lean.in
files by removing the final suffix. W20Spatial.Code is from
[the checked W20 provider](https://github.com/taco-jpg/p196-algorithm/tree/ccc7736705c69e03215cab8a94f934352e41eea6/research/checkpoints/w20-t240-spatial-seam).
The local obj directory combines the prebuilt P196 subdirectories by
symlink, with the equal A120Base object reused once. No central build
inputs were changed.

```sh
export LEAN_PATH=.:../obj:../../decimal-physical/build
for m in Excision Marker Ports
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for m in Excision Marker Ports
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker "$m"
done
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true Audit6a.lean
```

The accepted Excision and Marker compilations preceded the symlink
overlay and used .:../../decimal-construct/lean/.lake/build/lib/lean:../../decimal-physical/build:../../decimal-physical/provider:../../decimal-relative/lean/.lake/build/lib/lean.
Only the first P196 provider was needed at those steps. Verify6a.log
records the exact hashes, replay and 27 imported endpoints. The
Collision hash is recorded for the next check. It is not imported here.

Archive evidence6a.tar.zst (SHA-256 51fdd805ba97bad8591b50daa5da733fe1003c77a5ac23d35641beb5ca059461)
retains exact compiled objects and source/log pairs for attempts 12–18.
12 matched an outer append, fixed in 13. 14 was interrupted by a reboot
without a verdict. 15 compiled the same Marker source. 16 failed to
locate a transitive import in separate P196 object roots. 17 used the
combined root and diagnosed an extra tactic at line 37. 18 removes
that tactic. All accepted compile logs were empty.
