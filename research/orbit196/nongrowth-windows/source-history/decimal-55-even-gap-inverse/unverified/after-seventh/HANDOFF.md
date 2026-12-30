> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/decimal-fam5-inverse/unverified/after-seventh/HANDOFF.md).

# Residual-five handoff

**Stopped on owner direction.** This directory is an unverified source archive. It is excluded from the root reproduction script and the active build.

The [last fully replayed checkpoint](https://github.com/taco-jpg/p196-algorithm/tree/4dfed7f9e873c31275b2495267eae87b49487000/research/checkpoints/decimal-fam5-inverse) is commit `4dfed7f9e873c31275b2495267eae87b49487000` in draft PR #515. See the [summary and evidence](https://github.com/taco-jpg/p196-algorithm/tree/4dfed7f9e873c31275b2495267eae87b49487000/research/checkpoints/decimal-fam5-inverse/README.md), [seventh verification](https://github.com/taco-jpg/p196-algorithm/tree/4dfed7f9e873c31275b2495267eae87b49487000/research/checkpoints/decimal-fam5-inverse/evidence/seventh/verification.log), [reproduction script](https://github.com/taco-jpg/p196-algorithm/tree/4dfed7f9e873c31275b2495267eae87b49487000/research/checkpoints/decimal-fam5-inverse/reproduce.sh) and [coordination record](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8173961519). The proof base is `24312e308a8bac32b6d3105f1531c98e688690c3`. Both the family on the actual orbit of 196 and the overall decimal question remain open.

The existing claims concerning the even-gap imbalance, six preceding signed carries, and the signed carry relation giving 33 modulo 121 are covered by the third and fourth verified checkpoints. The old private session was unavailable after the interruption. No duplicate registration was made. The previous leases elapsed. No active claim is asserted here.

## Pending question

For a canonical positive integer y of width M whose folded word is `[2,12] ++ replicate r 9` and has no center, assuming y has a positive ordinary predecessor, is `(y + 11 * middle d M) % 121 = 33`? The final proposed criterion would replace the decoded-parent divisibility test with y modulo 121. This is an open obligation in this packet.

* [FamSyntax](FamSyntax.lean.txt) failed its first Lean elaboration. [Captured compiler output](FamSyntax-attempt1.log) records projection errors at line 63, an unknown identifier at line 70 and a mismatch at line 94. The failed elaboration is not evidence of any new theorem.
* [FamTarget](FamTarget.lean.txt) and [FamClass](FamClass.lean.txt) were drafted and never run. The planned endpoints are `parent_residue` and `divisible_three_exact`. No object from this packet passed replay or an imported axiom audit.

The last compiler process exited with status 1. No solver or verification process from this task remains active. No further task is scheduled.
