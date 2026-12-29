# Canonical hit phase and width

## Checkpoint 1

Based on main `24312e308a8bac32b6d3105f1531c98e688690c3`. All files in this packet are outside the active build. The verified part at this cut is the finite potential table only. The transfer to actual columns is in progress. P196 remains open.

`P196.HitPhaseWidth.PairBudget.finite_table` checks all 18 × 19 × 2 choices of a positive head a, a second pair sum b (both at most 18), and binary interior carry e. It verifies

    34 g + E + candidate + V(next) ≤ 17 + V(a,b),   V(a,b) ≤ 59.

The outgoing bit g and both successor entries are calculated by the two-column projection, including the reflected shift on growth. E is zero for the five pairs beginning with 8 and the six beginning with 17 listed in `exceptional`, and one elsewhere. A flat candidate costs 1, a growth candidate 21. These candidates can be false positives. The table does not establish that a projected path is physically attainable.

## Inputs and verification

Use Lean 4.19.0 release 6caaee842e94. The Foundation import is the existing `lean/P196/Foundations/LychrelDigitSums.lean` at the base commit, SHA-256 `ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57`. Its existing compiled object is `a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4`. This checkpoint reuses that input without replaying it. Lean executable SHA-256 `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023`, lean4checker SHA-256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`.

In a separate empty scratch directory copy the `.lean.in` source and imported audit under their supplied paths with the final `.in` removed. Make the matching Foundation object available at `P196/Foundations/LychrelDigitSums.olean`. Place both executables on PATH and run `python3 gate.py PairBudget`. The saved output records the original compile, replay and imported axiom audit. This is an isolated checkpoint, with no active registry or full repository verification claim.
