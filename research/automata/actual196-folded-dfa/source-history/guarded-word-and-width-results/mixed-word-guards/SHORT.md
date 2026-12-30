> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `126967e788dd32598dbf63c6974dee38640b2a04` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/126967e788dd32598dbf63c6974dee38640b2a04/research/checkpoints/folded-mixed-guard/SHORT.md).

# Mixed-word constraints for the combined guard

The exact [MixedShort](draft/MixedShort.lean.in) source frozen at `95ca383f219e7bb73945ff9f66695dc36bc3a182` passed Lean unchanged. Its [audited endpoints](draft/AuditMixedShort.lean.in), [provider map](draft/providers.json) and [final command log](logs/short01.log) resolve the original pending status of this module only. P196 remains open.

## The width-four exception

In `Fusion196.Mixed`, `both` is the conjunction of the [eight-state width guard](https://github.com/taco-jpg/p196-algorithm/blob/e0de65e05243c2071f4da4bfae03d36d36455f15/research/checkpoints/literal196-guard-entry/ShortGuardEight.lean.in) and the [six-state first-odd guard](https://github.com/taco-jpg/p196-algorithm/blob/b87abfefb06a12bb51e30252ce2343573190a677/research/checkpoints/seed18-image/guard/Seed18Guard.lean.in). Theorems `both_closed` and `both_seed` retain the literal seed and the original closure relation. For either the exact short-language guard alone or the combined guard, a nonempty mixed cycle at the learner state after pair 15 excludes every final mask. The respective endpoints are `short_cycle_not_separated` and `both_cycle_not_separated`.

Theorem `four_not_covered` proves that no word `([15,x],none)` passes the combined guard. The center restriction from the [six-state guard alone](GUARDS.md) therefore needs to change. After 15 and **one or more** symbols from 0, 1, 2, 10, 11, an N-state learner in a passing combined product must reject all present centers except possibly 8 and 18. After **two or more** such symbols it must also reject the absent center. The theorem makes no claim that any exceptional center can be accepted. In particular no constraint on a width-four off-guard terminal is inferred from that word alone.

Theorem `both_learner_cut` encodes this using one auxiliary Boolean per learner state. All five first successors are marked and marks propagate forward on those five symbols. A marked state rejects eight present-center slots. Every such successor of a marked state additionally rejects slot zero. Theorem `both_completion_with_cut` proves exact preservation of the canonical mask-completion criterion when conjoining this finite test. All original closure and safety requirements remain in the criterion.

## Evidence

The single original Lean 4.19.0 call ran for 497.765 seconds during shared host contention. Same-object replay took 23.428 seconds, then the fresh imported audit took 27.589 seconds. All three commands exited zero. Seven endpoints use only the allowed subset of propext, Classical.choice and Quot.sound. The original checked object is `objects/MixedShort.olean.gz`, SHA-256 after decompression `0fa7244cb6c8e33f073f5d587e8c3caf08f43f0a5d0719ad6bd18d701cede931`. For reproduction restore the pinned provider objects, including the [first mixed checkpoint](README.md) and [transfer](GUARDS.md), and rename the two source inputs without the trailing `.in` in a disposable directory. Run the same three-command loop on MixedShort. The [original harness](draft/run.sh) records the exact local paths.

No active build change or repository-wide integration claim.
