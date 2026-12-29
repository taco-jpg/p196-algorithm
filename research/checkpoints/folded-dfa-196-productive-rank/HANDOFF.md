# Continuation for the finite-certificate question

The original theorem remains open. Neither a passing automaton nor an unconditional contradiction is asserted. All files under `verified/` are exact copies of the successful pinned inputs, kept outside the active Lean tree for the coordinated batch. The original drafts remain under `drafts/`.

## Exact proof obligations

The [rank argument and equivalence](README.md) give a finite combinatorial formulation of the target. In `Fusion196.RankCancellation`, the remaining statement is `∀ s : Scheme, Clash s`. Combining a proof with `no_finite_dfa_196_iff_local_cancellation.mpr` gives the requested type directly. A counterexample would instead furnish an existential DFA through `certificate_of_no_clash`. To settle the positive direction in the requested format one would still need its concrete states and masks and the original checker.

The [HighCycle source](verified/HighCycle.lean.in) and [receipt](evidence/HighCycle.json) establish a second route toward a contradiction. For each positive k there is B such that arbitrarily late 196 folds have exactly the same state action on every k-state table as a whole family of pair words

```text
(a :: p) ++ (x :: b)^n ++ z
```

The same family works for every nonnegative n. The leading a is positive, x belongs to 9 through 18, and each of p, b and z has length at most B. The exponent zero is included. All words use the original center at that time. The symbol 9 permits an outgoing carry when a carry enters. Its presence alone does not imply a carry.

The arithmetic input is [CarryCountGrowth](https://github.com/taco-jpg/p196-algorithm/blob/2243e27cd9d8ec477c9c900cb7fc1a2daecdb008/lean/P196/CarryCountGrowth/CarryCountGrowth.lean). An outgoing carry requires a coefficient of at least 9. Counting those indicators over the full reflected word costs at most twice their number in the folded pairs plus one. The unbounded carry theorem therefore supplies arbitrarily many such positions. A pigeonhole argument selects one repeatable interval, and path shortening keeps an explicit positive leading symbol and a high pivot.

## Same-row result and stop record

[HighIntervals](verified/HighIntervals.lean.in) and its [receipt](evidence/HighIntervals.json) give arbitrarily late single actual rows with as many selected cuts as prescribed. For any two of those cuts the intervening block has more than the prescribed H coefficients of at least 9. The action is the same idempotent on every k-state table for all such intervals. A nonempty list of bounded-letter blocks with that same action can replace the interval without changing acceptance at the original center. No mixed product reaching a legal BadWord has been established.

Serotine researcher 591, task `p196-591-minimal-rank-ideal-recurrent-factor-language-closed-safe`, fence 2. Verified events 16188, 16284, 16371 and 16469. This is the owner-directed Work/Codex stop and native handoff. Branch `research/196-productive-rank-591` holds the source and receipts, with earlier drafts separate. No merge or retirement performed. All four modules passed individual compilation, independent replay and imported audits of 10, 9, 7 and 7 declarations respectively. The shared batch jobs failed elsewhere. The last shared job 162243251090 completed. No compute was started on the shared host and no process or automatic continuation remains in this lane.
