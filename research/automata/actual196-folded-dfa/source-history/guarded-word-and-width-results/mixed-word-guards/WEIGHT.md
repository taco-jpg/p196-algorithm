> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/folded-mixed-guard/WEIGHT.md).

# A weighted language extending the mixed-word cut

The [frozen MixedWeight source](draft/MixedWeight.lean.in) from `95ca383f219e7bb73945ff9f66695dc36bc3a182` passed all three checks unchanged. Its [exact imported audit](draft/AuditMixedWeight.lean.in) covers seven public theorems. The weighted test is a necessary constraint for the original `Closed` and `Safe` DFA. P196 remains open.

## Local test

In `Fusion196.Mixed`, the weight of a natural symbol x is `wt x = x % 10 + x / 10`. The allowed letters are 0 through 18 except 9. Begin with the forced pair 15, whose weight is 6, then follow any finite sequence of allowed letters such that **adjacent weights add to at most 9**. At a final weight r, reject every valid present center v with `r + wt v ≤ 9`. Also reject the absent center if `r ≤ 4`.

Theorem `reached_link` lifts each such prefix to the existing literal carry product with both choices of reflected carry. The low carry plus the delayed residue equals the last weight. Theorem `weighted_rejects` obtains the terminal restrictions from ordinary closure and safety, including the actual extra pair at an odd center.

Theorem `labels_iff` makes that unbounded rejection language equivalent to local constraints with one label in 0 through 10 per state. A witness is the minimum reachable weight, with 10 for states reached by no such prefix. A valid labeling need only satisfy the following.

- The label after 15 is at most 6.
- Whenever a label plus the next allowed letter's weight is at most 9, the successor label is at most that letter's weight.
- The same present and absent center tests above hold with the state's label in place of r.

Accepting the actual seed under closure forces the label after 15 to be at least 3. Thresholding labels at 2 recovers the earlier five-letter cut, by `rank_root_lower` and `rank_implies_cut`. This result alone does not certify all-time closure.

## Evidence

[Original command log](logs/weight01.log) includes the Lean 4.19 compiler, same-object replay and imported endpoint audit with per-endpoint axiom sets. All passed. Only propext, Classical.choice and Quot.sound appear. The original object is `objects/MixedWeight.olean.gz`, SHA-256 after decompression `b36331e2c247df2d17787d4b6ea30db5bafe9bef26c6dec4fbfe9b4a3ff0f2d9`. The unchanged [harness](draft/run.sh) ran under a single-module advisory lock as `flock -w 600 ../../.p196-lean-queue.lock timeout 1180 bash run.sh MixedWeight weight01`. Restore the original MixedCut objects and follow the [reproduction instructions](README.md). No repository-wide gate or active-build claim.
