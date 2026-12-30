> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/rec0-rotation/Result6b.md).

# A finite Boolean criterion for arbitrary rec0 T240 centres

Let B = 160^120. The following two statements have strict Lean 4.19
compilation, independent module replay and imported endpoint audits.

* Rec0Rotation.t240_bounded_iff reduces existence of a raw return in
  240 steps from 240 to 243 tiles to existence of a list C of length
  at most 2B+1 satisfying trial C. There are no periodicity, shape or
  scalar-tail assumptions on the input centre in the original problem.
* Rec0Rotation.finite_trial_iff removes the unbounded quantifier entirely.
  Its right side is the Boolean equality seek B halfTest = true.

For a successful trial, profile the recovered cycle at cuts 0 through B.
W20Spatial.code_lt and code_inj apply to all these Good profiles. The
ordered collision theorem gives two matching cuts. If |C| > 2B+1 the
larger cut satisfies the strict margin of shorten_cycle. Apply that
theorem and trial_complete to obtain a strictly shorter successful list,
of the same parity. Strong induction gives trial_bounded. This preserves
parity of the submitted shortest list. The representative can change
under rotation and shortening.

Every successful list is symmetric and bounded by trial_restrictions.
seek enumerates left halves of length at most B over 0 through 18.
halfTest tries both the even mirror and all 19 possible single middle
coefficients. seek_half_iff proves exactness at every finite cutoff.
The word at any passing list is an ordinary all-time certificate by
trial_seed. The full search is far too large to run this way. No value
for the complete Boolean test is claimed, no passing list has been
found, and the orbit of 196 is unresolved.

## Reproduction

Materialize the earlier sources through Result6a.md, then Bound.lean.in,
FiniteTrial.lean.in, Audit6b.lean.in and Audit6c.lean.in without their
last suffixes. Use the same combined P196 object root and checked
[W20 providers](https://github.com/taco-jpg/p196-algorithm/tree/435551c7777baf5af566a9f9c1f3a3ebc0436f27/research/checkpoints/w20-t240-spatial-seam).
Collision uses the existing finite-prefix injection theorem on main.
Provider object hashes are in both logs. The exact source SHA-256 values
are cb051c7fdae8caa547011f2549428a2af74cea836efa64fe1e6c28d3deca439e
for Code and 36ce9da88d308f4b465b7d0df79d81f7c9f9172cbbb83ebf774eb88ff7f80cbf
for Collision.

```sh
export LEAN_PATH=.:../obj:../../decimal-physical/build
for m in Bound FiniteTrial
do
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
for pair in Bound/6b FiniteTrial/6c
do
  m=${pair%/*}
  k=${pair#*/}
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 ../../rot-checker/.lake/build/bin/lean4checker "$m"
  flock -w 1200 ../../.p196-lean-queue.lock timeout 1140s nice -n 5 lean -j1 -DwarningAsError=true "Audit$k.lean"
done
```

Verify6b.log and Verify6c.log preserve all eleven endpoint types and
axiom sets. Archive evidence6b.tar.zst, SHA-256
7084c3fc43390d3a20ceaa47274a929c2c4675f4d65e9590f35a9afb059c92de,
retains the two checked objects and attempts 19–21. In 19, direct
elaboration of the concrete Fin projection exceeded the heartbeat
budget. In 20, repeated_value factors that projection out over any n.
The lower heartbeat setting now suffices. Attempt 21 checks the complete
Boolean criterion. Accepted compile logs are empty.
