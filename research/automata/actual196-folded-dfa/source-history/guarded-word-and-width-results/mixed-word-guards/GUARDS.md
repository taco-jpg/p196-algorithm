# The mixed-word constraint on a guarded learner

This extends [the original cut](README.md) at `0f32e7e4323f4103666ddb2500efed7c20fd0eae`. Every theorem here is in `Fusion196.Mixed`.

## How much guard coverage is needed?

Suppose the **product** `cross G M` passes the original canonical 196 certificate. If a nonempty word u over `[0,1,2,10,11]` returns the learner from its state after 15 to that same state, every positive power of u does too. The learner is forced to accept `([15],some 16)`, so accepting even **one** word `([15] ++ u^n,some 16)` with n positive in G would contradict the mixed rejection theorem for the product.

[MixedTransfer](MixedTransfer.lean.in) proves `guard_power_no_return` and `guard_tail_no_return`. Missing finitely many short widths is harmless for the no-return test. The power can depend on u. With an independently closed, seed-accepting guard, `guard_cycle_not_separated` makes a witnessed cycle an obstruction to *every* learner terminal mask. This is a necessary test on the learner transition table. It does not imply rejection of short off-guard words by that learner.

The stronger `guard_full_cut` requires guard acceptance for every nonempty mixed suffix at each of the nine relevant slots. It marks just learner states reached by such suffixes and proves the local cut on the original N states.

## A concrete guard with all nine slots covered

[MixedFilter](MixedFilter.lean.in) specializes to the [six-state predecessor guard](https://github.com/taco-jpg/p196-algorithm/blob/b87abfefb06a12bb51e30252ce2343573190a677/research/checkpoints/seed18-image/guard/Seed18Guard.lean.in). Its exact residual `residual15` after 15 and one further pair x is independent of later pairs and the center. It accepts precisely when x differs from 18. This includes every nonempty mixed suffix. The theorem `filter_learner_cut` therefore exports the whole nine-slot restriction on N learner states. Theorem `filter_completion_with_cut` proves that adding the cut preserves the exact `Separated` completion criterion in both directions. A positive mask is still missing.

## Checked evidence

Base `24312e308a8bac32b6d3105f1531c98e688690c3` with the first mixed checkpoint. [Additional pins](guard-providers.json) identify the unchanged imports from [PR512](https://github.com/taco-jpg/p196-algorithm/pull/512) and [PR540](https://github.com/taco-jpg/p196-algorithm/pull/540). Each supplied source Git blob was compared to the immutable GitHub file. The matching objects were imported read-only. [Original compile harness](run-3.sh) uses the shared paths. For independent reproduction, restore the upstream objects as described in the linked checkpoints, add their roots and the first mixed object directory to `LEAN_PATH`, then use the three-command loop from the original README for MixedTransfer and MixedFilter in that order.

| Lean 4.19.0 module | Exact compile, same-object replay and imported audit log | Checked public theorems |
|---|---|---:|
| MixedTransfer | [Transfer](logs/transfer02.log) | 9 |
| MixedFilter | [Filter](logs/filter01.log) | 5 |

All six commands passed. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The two compressed originals are under `objects/`. The [first transfer attempt](attempts/transfer01-MixedTransfer.lean.in) had a [failed arithmetic tactic](logs/transfer01.log) on a definitional equality. Its replacement uses explicit transitivity. No active source, catalog or full-build status changes. P196 remains open.
