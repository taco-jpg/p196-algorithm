> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/serotine11-first-hit/review/frontier_semantic_review.md). The [preserved original](frontier_semantic_review.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Global and profiled frontier semantic review

**PASS.** This is independent source/API inspection. No accepted compilation, kernel replay, or endpoint audit was repeated.

| Module | Source SHA256 |
| --- | --- |
| P196.Direct196Nongrowth.GlobalFrontier | 38f5b19db4e5389a63420efbf47f20a59db02ab1aab909b35c86de5aae954933 |
| P196.Direct196Nongrowth.ProfiledFrontier | aa03a99b7e45e7118f2833da84d28e1e51131da48b5c063caff7fc91e8cda259 |

## GlobalFrontier

- NongrowthRun begins at ordinary time t-k+1 and retains final width L through all local states j<=k.
- Local state k-1 is the supplied canonical source at ordinary time t; local state k represents the value at time t+1. Exactly k zero-carry additions connect them to the start.
- The constructor explicitly requires 1<=k<=t. Canonical uniqueness derives the start-width equality with L rather than assuming unrelated representations share a width.
- The actual last overflowing source is at time t-k. Its following canonical start e at time t-k+1 is on that same ordinary orbit; the preceding growth is not counted among the k nongrowth additions.
- literal_carries unfolds each earlier zero-carry width before using nested nextColumns at width L.
- The exhaustive conjecture-failure frontier retains first-hit minimality and the actual final palindrome explicitly. It does not exclude either overflow or nongrowth branches.

## ProfiledFrontier

- For every local source j<k-1, the next ordinary time t-k+1+j+1 is at most t. The explicit k<=t premise prevents truncated-subtraction ambiguity.
- An all-low earlier source would make its next ordinary value a palindrome, contradicting the retained no-earlier-hit hypothesis.
- The high witness is quantified as for every earlier j there exists an in-range i. Its index may differ between source times; no fixed shared high column is asserted.
- final_low concerns all coefficients of local source k-1. The first palindrome is the following state k; no high witness is demanded of either final source or final value.
- At k=1 earlier_high is vacuous. At k=2 and k=3 the checked Actual profiles apply at the same canonical start e,L with end time t+1.
- At k=4 only the full structural witnesses are retained. No pending Triple or ActualFour result is imported.
- The overflow alternatives are unchanged, and the strengthened equivalence still supplies a frontier rather than a branch impossibility.

No semantic discrepancy was found. Existing source-bound verification receipts provide the separate compilation/replay evidence. P196 remains undecided.
