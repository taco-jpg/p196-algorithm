# Native handoff for draft PR 533

The Work team stopped at the owner's request. All sources in this directory remain excluded from the active build. No solver was run for the proposed projection. No cyclic witness, all-time seed, decision about 196, or new canonical build is claimed.

## Checked result at the stop

The prior [exact terminal pair](https://github.com/taco-jpg/p196-algorithm/commit/a9752e7d5793e8911f72b49b2d0b17ff09e399f2) is generalized in [T72Paired](src/T72Paired.lean.txt). For every natural even phase t, nonempty X and arbitrary M and Y, `T72Preimage.paired_iff` equates the port and shared-row relation `Paired t X M Y` with `Splice t X M ∧ Splice (t+1) M Y`. Each Splice contains a bounded source and the complete original MovingWall equation. This establishes two-step compatibility at each of the 36 positions. Actual rows that close together are missing.

The first compile failed. [Attempt 02](evidence/T72Paired/02/record.json) passed Lean 4.19.0, the matching official checker and an imported axiom audit before the stop. All three endpoints `paired_sound`, `paired_complete`, `paired_iff` depend on propext, Classical.choice and Quot.sound. The [audit](evidence/T72Paired/02/audit.log) prints their exact types. The checked object SHA-256 is `bac6077d148f793f02633923afeef0ab5ce264a23c6d6d4ae3c5802d3ae657b1`. Use the same import paths and original base as [PAIR.md](PAIR.md), adding T72Paired after T72Physical.

```sh
export LEAN_PATH="$PWD/lib"
lean -j1 -DwarningAsError=true -R src -o lib/T72Paired.olean src/T72Paired.lean
lean4checker T72Paired
lean -j1 -DwarningAsError=true evidence/T72Paired/02/Audit.lean.txt
```

## Unchecked work for the successor

The prior Serotine tasks were `p196-pr533-v3-constructive-joint-terminal-word-retention-and-return` and `p196-pr533-v3-12-symbol-neutral-run-projection-positive-temporal-cycle`. Discussion events 16330, 16394 and 16422 record the scope. The owner stopped the queue before T72Encode began compilation. Its waiting job exited 130. T72Step was never submitted.

[drafts/stop](drafts/stop) stores the exact unchecked sources separately. T72Encode and T72Step are the constructive drafts. The proposed representation uses the true outgoing low and high bits L and H of x, with code x+1+H−10L and companion x+1+L−10H. The intended proof must handle runs of 9, both exterior carries and the terminal gate. A positive use requires a cyclic sequence of 36 compatible pairs and a proof that replacing each even source by the previous actual output preserves its entire successor. The closing output must then be the literal starting junction for the original `V3JunctionClosure.positive_lychrel_of_junctions`. The other files are older unverified alternatives, some defining names also used in T72Moves. They are not a build set. T72Census and T72Orbit retain their pending status from PAIR.md. 
