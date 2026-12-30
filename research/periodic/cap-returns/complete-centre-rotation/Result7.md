> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result7.md).

# The exact 80-step alternatives in a complete T240 return

Lap C D means that sweep C 10 returns precisely the pair (D,true).
This is a deterministic partial map and preserves length. It checks
every one of the ten underlying eight-step extractions. The following
statements are about literal coefficient-list equalities.

* Rec0Rotation.trial_laps gives a pointwise equivalence between a passing
  trial C and three linked applications C → D → E → C. The map operates
  on shortest centres.
* lap_actual takes any bounded source C and a successful Lap C D. For
  every positive reserve q, the actual 80-step iteration from the
  template at q with C equals the template at q+1 with D. trial_actual
  therefore gives a full 240-step return on the submitted C itself
  already at q=1.
* trial_split and three_no_short distinguish a fixed point from a
  three-cycle of pairwise distinct centres. In the latter case the
  template with the original centre and the prescribed gain does not
  return at 80 or 160 steps, at any positive reserve. These are raw list
  inequalities. They do not assert inequality of numerical evaluations.
* t80_fixed_iff uses the existing peak rotation and extraction at N=10
  to prove existence of a full T80 return at q=80 exactly when some
  Lap C C holds. This is an existence equivalence and allows rotation.
* t240_fixed_or_three says the original T240 existence problem is
  equivalent to T80 existence or a genuine three-cycle of this partial
  map at common length ≤ 2·160^120+1. No T80 exclusion is imported.
  Shortening need not preserve distinctness. If shortening results in
  a fixed point, it goes to the first branch of the disjunction.

There is no accepted witness or negative verdict here. Neither branch
settles the trajectory of 196.

## Verification

Use the same materialized imports, providers and versions as Result6b.md.
Remove the final .in suffix from the three source inputs and Audit7.

```sh
export LEAN_PATH=.:../obj:../../decimal-physical/build
for m in Lap LapOrbit Fixed
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for m in Lap LapOrbit Fixed
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker "$m"
done
flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true Audit7.lean
```

Verify7.log records the hashes, kernel replay, and all fifteen imported
types and axiom lists. The accepted compile logs are empty. Archive
evidence7.tar.zst, SHA-256 b093e5c2f3a281279c09faff9d3e81751a18304c0a55a5a033726941de742687,
retains the exact object files and attempts 22–25. Attempt 22 exceeded
the deterministic elaboration budget on a concrete pair projection.
Attempt 23 factors that step through sweep_pair with the budget unchanged.
