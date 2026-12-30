> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/actual196-exact-cell-joins-handoff/README.md).

# Width growth and even blocks · native handoff

Work stopped by owner direction. No active compiler, queue job or follow-up task is owned by this lane. No branch retirement or main integration was attempted. The [last complete checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/dac513d3014c005b2ba8bb74c8da8ba08f75bc58/research/checkpoints/actual196-exact-cell-joins) provides the exact dependencies including CarryWindow. All files here remain outside the active Lean build. P196 is open.

## Existing verified work

The [carry reversal result](https://github.com/taco-jpg/p196-algorithm/commit/dac513d3014c005b2ba8bb74c8da8ba08f75bc58) also yields constraints on the **actual decimal digits** of an intermediate integer. The source width is K. Growth gives a child of width K+1, with units-first digits d. Extend the true source carry c to cut K+1 by zero.

* `EvenWindow.lean.in`, `adjacent_identity`, `ordinary_adjacent_iff`. A palindrome on the following step is equivalent to alignment of the source carries c(i+1)=c(K−i) and, for every i < K, d(i)+d(i+1)+c(i+2) ≤ 9+c(i). Alignment makes the left side exactly the new reflected sum at i+1 plus c(i). Symmetry at the ends includes the otherwise missing column zero.
* `block_integral`, `even_digits`, `actual_even_digits`. Add these inequalities on every second position. Any block of length 2k starting at a has sum at most 9k+c(a)−c(a+2k). In particular the sum is at most **9k+1**, or **9k** when a=0. This holds at every width, including blocks touching the appended leading digit.
* `SharpEven.lean.in`, `sharp_even_digits`. For every positive k, a positive ordinary input of width 4k+3 has a growing child with a palindromic successor, simultaneously attaining the two bounds at a=0,1. Its paired word has ends 14 and interior 4,5,4,…,5,4. These are witnesses for the universal bounds. No occurrence in the orbit of 196 is assumed.

See `checked/observed-results.txt` for commands, observed exit codes, immutable hashes and imported endpoint axioms. The checked source files have the inactive suffix .lean.in. The objects were checked in the original isolated checkout. No fresh verification or new host operations were requested at shutdown.

## Unfinished work

* `pending/DigitLabels.lean.in` is attempt 2, source SHA-256 b2b49a59f8ec5508a9ff8aadb04837e1e6b8b8d084163efc3946309995799d91. The command `lean -j1 -s131072 -o objects/DigitLabels.olean DigitLabels.lean` exited 1 in 1.48138 seconds. Three goals remain in actual_labels, lines 128 and 129 each with 1 ≤ 1, line 132 with 0 ≤ 0. No replay or imported axiom acceptance. Attempt 1 also failed on the endpoint cases.
* `pending/FalseLabels.lean.in` is an uncompiled draft dependent on DigitLabels. It tests the physical versus freely chosen boundary-bit distinction at 1599. `pending/surveyLabels.py.in` is the saved exploratory script draft and was not used by Lean.
* `pending/pair-witnesses.json` is an exploratory array already computed before the stop. Index 10a+b is an ordered pair of consecutive digits read from the left in a growing or flat child step(m) with palindromic step(step(m)). A positive entry is a candidate m. Zero means no candidate recorded. This does not prove a global exclusion or a complete alphabet. The search used m from 1 through 99999 and symmetric source words at widths 6, 7 and 8 with coefficients 0 through 18 and the standard head and center restrictions. No formal classification was run. There is no live claim for that exploratory continuation.

## Coordination

The original Serotine lease was `p196-actual196-next-hit-observation-obstruction-time93-single-parity-permutation`, fence 1. The original source checkpoint was announced in event 15826. The lease expired during interruption. The private session did not survive the interruption. No second registration was made. The completed [time-93 update](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173651394), [carry reversal update](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173875138) and [later labels scope](https://github.com/taco-jpg/p196-algorithm/pull/513#issuecomment-8173951222) were recorded through GitHub. This lane releases all remaining work to the native team. No all-time exclusion or counterexample for 196 is claimed.
