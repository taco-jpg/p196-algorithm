> **Archived research and reproduction context.** Read the [original-snapshot reproduction guide](../../../../docs/reproduction/ARCHIVED_RESEARCH.md). The command blocks and saved verification records below use the original snapshot `150879adbd4c6903b98dae269e22161458c384e8` and its original module identities. Run them only in the isolated original worktree described there. A moved source or a historical success is not current Lean acceptance. Failed, uncompiled, conditional, and superseded items retain their stated status.
>
> The complete original document and path remain in [preserved Git history](https://github.com/taco-jpg/p196-algorithm/blob/150879adbd4c6903b98dae269e22161458c384e8/research/checkpoints/literal196-guard-entry/README.md).

# Entering a tail guard at the first five-digit state of 196

**P196 is open.** Four Lean 4.19.0 modules establish the exact initialization of a proposed guarded search. They remove one documented false path. The outstanding task is a proof that every required learner cell is disjoint from all guarded bad inputs at widths of at least five.

## The first five folds

Each word records the outer pair sums followed by a distinct optional center. Its numerical column value already describes the **next** decimal integer.

| Time | Current integer | Pairs | Center |
| ---: | ---: | --- | --- |
| 0 | 196 | 7 | 18 |
| 1 | 887 | 15 | 16 |
| 2 | 1675 | 6, 13 | absent |
| 3 | 7436 | 13, 7 | absent |
| 4 | 13783 | 4, 11 | 14 |

The first four folds are the list `early`. The fifth fold is `cut`. The proof imports `first_steps` and `no_palindrome_through_100` from [the foundation](../../../../lean/P196/Foundations/LychrelDigitSums.lean). It uses the [exact row joins](https://github.com/taco-jpg/p196-algorithm/tree/cf9c0805b7ce872ba779a2dc4b1ab172e5133d0d/research/checkpoints/actual196-exact-cell-joins) and [guarded product](https://github.com/taco-jpg/p196-algorithm/tree/4909c25e396a1b682b5201f633950669d8c60979/research/checkpoints/relative-guard-196) unchanged.

## Verified statements

All declarations below are in `Fusion196.Entry`.

* [WidthFiveEntry](WidthFiveEntry.lean.in) proves `entry_literal`, `early_iff`, `early_safe` and `early_successor`. For an arbitrary admissible row, membership of its word in the four-element exception list is equivalent to representing an actual orbit state at some time below four. This allows arbitrary extensions outside the active width. Every such row is safe and its successor lies in the list or equals the exact cut.
* [AttachTail](AttachTail.lean.in) defines `installed P` to admit those four words and every word of width at least five satisfying P. The theorem `stable_iff` gives both directions. The installed predicate is stable from the original folded 196 seed exactly when P holds at the cut and is preserved on admissible inputs of width at least five. No earlier P values are required.
* `bad_only_tail` removes the four short words from the bad-cell test. `decimal_of_tail` uses this identity and the published relative soundness theorem. Its required cells **still include the prefix**. Learner transitions and safety beyond the cut remain open obligations.
* `exactShort_stable` specializes to an unrestricted tail. `switch_removed` excludes the precise [three-row false conflict](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8172073552) for every P, retaining the true fold [6,13] and excluding its width-four substitute [6,7]. This leaves other possible choices of representatives open.

## Concrete short guard

[ShortGuardEight](ShortGuardEight.lean.in) implements the language `exactShort` by a DFA with eight states. Its start state branches on 7, 15, 6, 13 or another first pair. After the second pair, the two exact short even words enter an accepting sink. Every other two-pair word needs a present center. A third pair always moves to the accepting sink.

`guard8_exact` proves the equivalence on every word. `guard8_seed` and `guard8_closed` supply the two independent guarded-product premises. `guard8_mixed` supplies the center-16 condition for [15] followed by any nonempty list, as requested for the [mixed-word restriction](https://github.com/taco-jpg/p196-algorithm/pull/530). No minimum-state claim is made.

## A false path at the very next width

[WidthFiveSwitch](WidthFiveSwitch.lean.in) tests the proposed width-five substitute from the author of [PR513](https://github.com/taco-jpg/p196-algorithm/pull/513). The genuine source 13783 has fold ([4,11],some 14) and produces 52514. The substitute 10723 has fold ([4,2],some 14), produces 43424 and then the palindrome 85858. The rows agree on width, first-letter cell, center and the next value modulo nine.

`residual_conflict` proves a guarded bad path in the first-letter learner and proves that no consistent six-row bad path exists from 196. The actual 196 sequence never branches this way. More generally `cut_distinct` shows that a learner separated for `installed P` must distinguish [4,11] and [4,2] whenever P admits the substitute and its successor. This is a conditional necessary transition inequality for a learner. It makes no claim that both words belong to an arbitrary strengthened guard.

## Evidence and reproduction

The base is `24312e308a8bac32b6d3105f1531c98e688690c3`. [providers.json](providers.json) records the unchanged sources and imported objects. All 29 main source and object pins matched the existing join manifest. The four concurrent module sources matched its published checksums. Existing dependencies were used read-only. Compilation, same-object replay by lean4checker v4.19.0 at `e11f65c651edd58d68ba260015d2bfde5102cd7f`, and fresh imported endpoint checks all exited zero. Each audited declaration uses a subset of propext, Classical.choice and Quot.sound.

| Module | Compile | Kernel replay | Imported axiom audit |
| --- | --- | --- | --- |
| WidthFiveEntry | [134.9613 s](receipts/WidthFiveEntry.3.compile.log) | [61.4758 s](receipts/WidthFiveEntry.3.replay.log) | [6 endpoints](receipts/WidthFiveEntry.3.audit.log) |
| AttachTail | [3.4437 s](receipts/AttachTail.1.compile.log) | [2.2859 s](receipts/AttachTail.1.replay.log) | [9 endpoints](receipts/AttachTail.1.audit.log) |
| ShortGuardEight | [11.5988 s](receipts/ShortGuardEight.2.compile.log) | [2.8448 s](receipts/ShortGuardEight.2.replay.log) | [5 endpoints](receipts/ShortGuardEight.2.audit.log) |
| WidthFiveSwitch | [498.925 s](receipts/WidthFiveSwitch.1.compile.log) | [24.038 s](receipts/WidthFiveSwitch.1.replay.log) | [8 endpoints](receipts/WidthFiveSwitch.1.audit.log) |

Three failed elaborations are preserved in `attempts/` and `receipts/`. The successful proofs use only the pinned Lean toolchain. Checked objects are gzip-compressed and base64 encoded. To reproduce with the same imports, provide the main object root as `P196_OBJECTS`, the pinned join checkpoint directory as `JOINS`, and the official checker path as `CHECKER`, then run `bash reproduce.sh` here. The new sources stay outside the active build pending review. These are module-level checks, with no full-build claim.
