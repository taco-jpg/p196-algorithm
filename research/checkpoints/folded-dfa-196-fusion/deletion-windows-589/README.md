# Deletion windows for 196

Owner handoff from Serotine #589, task `p196-dfa-arbitrary-accepted-prefix-all-pair-deletion-pumping`, fence 1. Work stopped by owner. Source snapshot [5fb4e66](https://github.com/taco-jpg/p196-algorithm/tree/5fb4e66bb105b44c9f60af09e015b709270ae8b9/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/). Shared baseline `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`. No changes to the original DFA definitions.

## Checked results

* [UniversalDeletion](https://github.com/taco-jpg/p196-algorithm/blob/73cdb643ecf1a1d07091e999e6fee68713af1286/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/02/UniversalDeletion.lean.txt) is the checked source at blob `0771f72c30ed578f4984bd38e745f4005c994820`. [Serial job 162243251090](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446906862/job/162243251090) at runner commit `8aa7158e238aabeed8cb215e523ed5fe52d5a4e5` compiled it under Lean 4.19.0, ran independent kernel replay and passed the imported audit for all 14 declarations. Other modules in the same job failed.
* [DeletionWindows receipt](verified/162235544327.json) covers 11 declarations for independent deletions in arbitrarily many windows of actual accepted rows.
* [RowWalks, LiftedHigman and GapCount receipt](verified/162240824442.json) covers 30 declarations including the finite-family sublist order and a coloring obstruction for fixed deletion weight. Their exact sources are in [verified](verified/).

The checked theorem `Fusion196.UniversalDeletion.no_finite_dfa_196_iff_deletions` reduces the original statement to `∀ k, 0 < k → Conflict k`. In each reduction a single shorter word must embed as a sublist of cut-colored edges for every coloring of the longer word, retaining endpoint colors. The embedding may depend on the coloring. Each step allows fresh colors. Conflict means reaching an admissible BadWord from the seed by such reductions and actual arithmetic. The reverse direction uses the well-quasi-order and finite residuals to obtain a finite DFA from any conflict-free color count.

The all-k conflict statement remains open. No complete pumped family with bad continuations or passing original DFA was obtained. The finite observations in [DeletionWindows.md](DeletionWindows.md) do not resolve this.

## Unverified sources retained separately

* [BackwardDeletion revision 2](https://github.com/taco-jpg/p196-algorithm/blob/2f2cf2d4badfeaf503b3051c5640e7d07939b00c/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/02/BackwardDeletion.lean.txt) corrects an endpoint type mismatch in revision 1. It proposes stabilization of the backward search for each color count.
* [UniversalCuts revision 3](https://github.com/taco-jpg/p196-algorithm/blob/5fb4e66bb105b44c9f60af09e015b709270ae8b9/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/03/UniversalCuts.lean.txt) revises the namespace and tree successor proof from revision 2. It proposes arbitrary chains of ordered prefixes in late actual rows.
* [DeletionTransport revision 1](https://github.com/taco-jpg/p196-algorithm/blob/c666f46026c5656894845081f854485f7bff265a/research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/01/DeletionTransport.lean.txt) proposes that a shortening with k·46ⁿ colors propagates through n physical updates with k colors. Here 46 is the size of the physical state list.

No runs requested after the stop order. Outstanding intake requests withdrawn in Serotine 16472.

## Extract from the completed job

```
2026-12-29T04:15:17.9556308Z INTAKE 73cdb643ecf1a1d07091e999e6fee68713af1286 research/checkpoints/folded-dfa-196-fusion/deletion-windows-589/drafts/02/UniversalDeletion.lean.txt UniversalDeletion 0771f72c30ed578f4984bd38e745f4005c994820
2026-12-29T04:15:17.9558932Z SOURCE UniversalDeletion c644595e7cfb967fe965f8e4b8c962813e21e726c1605e5e8287d3caada645c2
2026-12-29T04:15:18.8394049Z 'Fusion196.UniversalDeletion.no_finite_dfa_196_iff_deletions' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-29T04:15:18.8394907Z COMPILED UniversalDeletion b2595ef1633ef2844fc95f616b9056188263ff9f7bdd62c793a76ee706e8ad8f
2026-12-29T04:17:11.7915972Z KERNEL UniversalDeletion 0
2026-12-29T04:17:41.5724540Z IMPORTED_AUDIT UniversalDeletion 14 PASS
```
