> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/b13-reduced/REPORT.md). The [preserved original](REPORT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Original B13 same-row predecessor reduction

Status: SOURCE REVIEWED ONLY. Lean compilation, official kernel replay and endpoint axiom audit remain pending. P196 remains unresolved.

## Statement

For the original `capsB width rows = true`, with `b = 0`, `80` or `160`, suppose the actual row at `b+52` starts with `[13,17,2,13,Y]` for `Y` in `{8,17,18}`. The actual row `Q` at `b+49` necessarily satisfies

- `Q.take 4 = [10,8,6,6]`;
- `Q.getD 4 0 = 5` or `7`;
- `Q.getD 4 0 = 5` implies `highCarry (b+49) Q 5 = 0`.

The second endpoint obtains exactly this same conclusion from the explicit actual row53 premises `third = 6` and `fourth >= 12`. The lower bound is a premise, never an imported forward-law claim.

## Proof composition

`Terminal53B13Fifths.caps_phase52_b13_fifth_history` retains two correlated actual row49 branches. In the fourth1 branch, fifth belongs to `{10,12,13,15,17}`, with fifth10 implying the same depth-five high inlet1. These are precisely the hypotheses of `Terminal49OneBack.caps_phase49_four_one_large_fifth_impossible`. Its contradiction eliminates that branch. The fourth6 branch then uses `caps_phase52_b13_six_fifths`, which retains fifth5 or7 and the original carry implication. No row or inlet is selected independently.

This is a thin API composition: it adds no enumeration, solver call, cap witness or new carry identity. Its source depends on pending source-reviewed packages; it is not an accepted theorem until the canonical gate succeeds.

## Files and endpoints

Checkpoint source: [Terminal53B13Reduced.lean.txt](Terminal53B13Reduced.lean.txt).

- `W20ScalarT240.Terminal53B13Reduced.caps_phase52_b13_reduced`
- `W20ScalarT240.Terminal53B13Reduced.caps_phase53_six_lower_reduced`

Independent source/API review: Git blob `5cbf91b5c4477869df96b556397ddde3b774dabd`. The review inspected exact dependency blobs `97d5f0bc65979ce2b525350fc7a8eb3b7c47305b`, `b523b79ef339705594345bca7ba050d15072212d` and `4ce857517064cf4424771ebcd0d313828cc2aacf`. No compiler acceptance is claimed by that review.
