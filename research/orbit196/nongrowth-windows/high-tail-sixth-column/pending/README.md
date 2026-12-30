> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/decimal-high-tail-ports/pending/README.md).

# Six-column Q and R checkpoint

At the time of this snapshot both proposals below are unverified. Use the [checked high-tail separation](../README.md) as the existing starting point. Sources are inactive. No conclusions about an occurrence in the 196 orbit follow from this checkpoint.

## Q modes

`HighTailQPorts.canonical_tail_eighteen_q_sixth` attempts to force width at least eleven and retain both Q clocks. It imports only `HighTailSixth` and the original classifier [5033da98](https://github.com/taco-jpg/p196-algorithm/commit/5033da98f3735d425b9ab8c1d6425d5c7f7c212f), source `b6f359cea11444a3ac689d528736435ff91ac02f`, object `7da71866a36b0fc0287c0a4fc0bdc040c22d9a9c`. Both are fixed. The first strict single-thread compilation was submitted on the shared machine. It had not produced a receipt at the last observation. No parallel retry was started.

## Candidate finite cuts

For a nongrowing Q→P step in the O18 branch the proposed roots are [4,15,4,9,14,0], [4,15,4,9,14,4], [4,15,4,14,13,10] and [4,15,4,14,13,14]. For the growing step, the candidate cuts address only four earlier R prefixes with third coefficient 9. All four R alternatives with third coefficient 14 are left open.

The untrusted calculation `node reproduce-ranks.mjs` scans both complete six-column local predecessor relations, allowing all sums 0 through 18 with a positive first sum, two incoming high carries, and the growth terminal guard. It uses a depth bound of 12 and a 500-row cap. A hit on either limit aborts the computation. On the eight selected roots it returns 292 distinct rows, 318 parent entries and tentative rank bounds 5,5,5,5 and 3,3,3,3. The first four roots alone account for 269 rows. These counts were obtained by executing the script body in V8.

`HighTailQRank.lean.in` submits all 292 rows to the original kernel-checkable rank and fast-predecessor interfaces. It proposes to exclude a width-six target at every covered node by symmetry, so the previous width remains at least six when the induction projects the full incoming map. The existing five-column age theorem has a fixed prefix width. Its conclusion cannot simply be applied to these six-column words.

All six transitive provider source and object pairs were SHA-256 matched to the historical identities in [PROVIDERS.json](../PROVIDERS.json). The independent FastInverse recovery was confirmed against the exact compressed GitHub carrier. No provider compile or replay was requested. Final compilation, replay, imported audits and the consumer joining the two proposals are still required.
