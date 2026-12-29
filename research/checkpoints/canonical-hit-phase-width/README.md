# Canonical hit phase and width

## Source checkpoint for the strict plateau restriction

**Unverified** `Plateau` and `Actual` drafts, held outside the active build while the shared Lean host drains existing jobs. The proposed all-time consequence is conditional on a hit. Its sole new external input is `SharpWidth` from [PR 513, commit 3f4a5ba](https://github.com/taco-jpg/p196-algorithm/tree/3f4a5ba4bc9c1614977b7582579cc9a6197d5062/research/checkpoints/actual196-exact-cell-joins). Only `plateau116` at offsets zero and four and the width bridge are consumed. No recalculation of the 196 prefix is requested. The four accepted local modules remain pinned at [f274d16f](https://github.com/taco-jpg/p196-algorithm/commit/f274d16ff416faf9e4a4321d49eddcf917abe8d1).

## Pending sharpness and supplied-row checkpoint

The original strict compile command `python3 gate.py Sharp` is pending under substantial shared host contention. Its input and audit are preserved here, with `HeadBudget` as the **unverified** immediate consumer. Neither module adds a checked assertion at this cut. The proposed endpoint asks if a positive-duration return to the first pair sum at maximal growth can have a palindromic final output only at duration two. Separate inputs 9099 and 900 target sharpness for final and interior hits. All four previously verified modules and their original logs remain intact.

## Checkpoint 3

The `Outer` module removes the second-column return premise. `P196.HitPhaseWidth.outer_return` starts at any positive canonical number and keeps all columns and carries in the same ordinary orbit. Suppose k ≥ 5, the *first* pair sum returns, and 2·ΔW ≥ k. Then 2·ΔW = k, and each step is either 8→17 without growth or 17→8 with growth. Every output from time 1 through k is nonpalindromic. The second pair sum at the return is unrestricted.

The local rank `U` refines Foundation's `CarryHistory.outerPotential`. Its inequality is 20·ΔW + U(end) ≤ 10·k + U(start). The checked `head_path` shows that equality forces either the stated alternation with zero candidate charge or a duration at most four, bounded by the initial two-column countdown `life`. That countdown uses the actual reflected carry even when the head is 9. No physical realization of an abstract edge or arbitrary duration is assumed.

Run `python3 gate.py Outer` after the three earlier commands. This checkpoint adds six imported endpoints, all checked. The first failure and proof repair for the definitional equality of widths are both retained. No full build or all-time 196 resolution is claimed.

## Checkpoint 2

For every positive canonical decimal input, at any starting width L and duration k, let W be the actual output width at k and V the finite potential on the first two pair sums. Use zero for a missing second coefficient at width one. On the actual k additions count

* E, the number of source times outside the eleven pairs below,
* F, the number of palindromic outputs without growth,
* G, the number of palindromic outputs with growth.

Theorem `P196.HitPhaseWidth.canonical_budget` proves

    34 W + E + F + 21 G + V(end) ≤ 34 L + 17 k + V(start).

The eleven pairs are (8,b) for b in {11,12,13,14,16} and (17,b) for b in {3,4,5,6,8,13}. The bound counts arbitrary visits and continues through earlier palindromes. The accompanying `Trace` preserves the positive leading digit and all indexed canonical columns and carries through the terminal carry at each time.

`hit_budget` retains an arbitrary specified hit including its actual final carry. `saturated_return` proves that if 2W = 2L + k and V(end) ≥ V(start), all k sources belong to the eleven pairs and every output at times 1 through k is nonpalindromic. Returning to both initial pair sums is sufficient. Time zero is unrestricted. No claim that such intervals cover the 196 orbit is made. **P196 remains open.**

## Evidence

The three modules passed strict Lean compilation, official lean4checker replay and separate imported axiom audits, 13 named endpoints in all. All reported axioms are drawn from `propext`, `Classical.choice`, `Quot.sound`. See the exact JSON outputs in `logs` and the retained first Physical failure in `failures`. The repair replaces one single-digit definitional reduction with simplification and closes two numerical goals. No statement was weakened. These modules are outside the active build.

After preparing the empty scratch directory described below, run each command in order.

```
python3 gate.py PairBudget
python3 gate.py Physical
python3 gate.py Run
```

Do not copy the archived logs or failures into the scratch directory. The gate skips a stage with a pre-existing completed log. A fresh directory produces independent logs.

## Finite certificate

Original table checkpoint [c2bcbb05](https://github.com/taco-jpg/p196-algorithm/commit/c2bcbb050ffd3aab8a4ff90fe5fa1063421078f8), on base `24312e308a8bac32b6d3105f1531c98e688690c3`. `P196.HitPhaseWidth.PairBudget.finite_table` checks all 18 × 19 × 2 choices of a positive head a, a second pair sum b (both at most 18), and binary interior carry e. It verifies

    34 g + E + candidate + V(next) ≤ 17 + V(a,b),   V(a,b) ≤ 59.

The outgoing bit g and both successor entries are calculated by the two-column projection, including the reflected shift on growth. E is zero for the five pairs beginning with 8 and the six beginning with 17 listed in `exceptional`, and one elsewhere. A flat candidate costs 1, a growth candidate 21. These candidates can be false positives. The table does not establish that a projected path is physically attainable.

## Inputs and verification

Use Lean 4.19.0 release 6caaee842e94. The Foundation import is the existing `lean/P196/Foundations/LychrelDigitSums.lean` at the base commit, SHA-256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`. Its existing compiled object is `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. This checkpoint reuses that input without replaying it. Lean executable SHA-256 `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`, lean4checker SHA-256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`.

In a separate empty scratch directory copy the `.lean.in` source and imported audit under their supplied paths with the final `.in` removed. Make the matching Foundation object available at `P196/Foundations/LychrelDigitSums.olean`. Place both executables on PATH and run `python3 gate.py PairBudget`. The saved output records the original compile, replay and imported axiom audit. This is an isolated checkpoint, with no active registry or full repository verification claim.
