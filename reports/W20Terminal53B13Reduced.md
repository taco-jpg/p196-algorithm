# Original B13 same-row predecessor reduction

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

## Statement

For the original `capsB width rows = true`, with `b = 0`, `80` or `160`, suppose the actual row at `b+52` starts with `[13,17,2,13,Y]` for `Y` in `{8,17,18}`. The actual row `Q` at `b+49` necessarily satisfies

- `Q.take 4 = [10,8,6,6]`;
- `Q.getD 4 0 = 5` or `7`;
- `Q.getD 4 0 = 5` implies `highCarry (b+49) Q 5 = 0`.

The second endpoint obtains exactly this same conclusion from the explicit actual row53 premises `third = 6` 和 `fourth >= 12`. The lower bound is a premise, never an imported forward-law claim.

## Proof composition

`Terminal53B13Fifths.caps_phase52_b13_fifth_history` retains two correlated actual row49 branches. In the fourth1 branch, fifth belongs to `{10,12,13,15,17}`, with fifth10 implying the same depth-five high inlet1. These are precisely the hypotheses of `Terminal49OneBack.caps_phase49_four_one_large_fifth_impossible`. Its contradiction eliminates that branch. The fourth6 branch then uses `caps_phase52_b13_six_fifths`, which retains fifth5 or7 和 the original carry implication. No row or inlet is selected independently.

This is a thin API composition: it adds no enumeration, solver call, cap witness or new carry identity. Its source depends on pending source-reviewed packages; it is not an accepted theorem until the canonical gate succeeds.

## Files 和 endpoints

Canonical source: `lean/P196/W20ScalarT240/Terminal53B13Reduced.lean`.

- `W20ScalarT240.Terminal53B13Reduced.caps_phase52_b13_reduced`
- `W20ScalarT240.Terminal53B13Reduced.caps_phase53_six_lower_reduced`

Independent source/API review: Git blob `5cbf91b5c4477869df96b556397ddde3b774dabd`. The review inspected exact dependency blobs `97d5f0bc65979ce2b525350fc7a8eb3b7c47305b`, `b523b79ef339705594345bca7ba050d15072212d` 和 `4ce857517064cf4424771ebcd0d313828cc2aacf`. No compiler acceptance is claimed by that review.

<!-- w20-post50-23:start -->

## Changed-only canonical verification

Verification: source `b1388a5bee75b4e02b317659ccc5754b7f4ddf69` against accepted50 publication `eb9eacc82540dba8743515d5a201f7d4bb8c37f7` passed the unchanged canonical verifier for23 new modules,13 groups and70 endpoints. All23 received first official replay. All50 earlier accepted keys and87 authenticated foundation objects remained unchanged; none received a new compilation or replay invocation. The original50 workflow remains recorded as a mathematical/resource pass followed by a maintenance failure, with its separate successful publication recovery retained. Unselected peer objects with earlier receipt-authenticated acceptance retain their actual missing ledger entries; no keys were invented. Twenty-one genuine previously compiled but unreplayed objects were reused; their earlier object-bound compile times were added to first replay, while failed no-object and diagnostic-only costs remain separate retained evidence. Current compile-plus-replay time was measured under one worker,6GiB virtual memory and1200 seconds per module. Historical costs remain attached to the same objects; unknown earlier cost is not reported as zero. Every registered hypothesis remains explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](research/W20Post50Integration/verification.json) | [Source manifest](research/W20Post50Integration/source_manifest.json) | [Object and resource binding](research/W20Post50Integration/cache-binding.json)

<!-- w20-post50-23:end -->
