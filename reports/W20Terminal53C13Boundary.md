# C13 fifth-coordinate boundary

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

## Same actual moving edge

The reusable `caps_phase48_fifth_ge_high` endpoint applies to original `capsB`, any width at least6, 和 each independent offset0/80/160. It states

$
(Q_{48}[4]+H_{48}(5))\bmod10\le Q_{49}[4].
$

The source depth-five carry is the actual normalization output. It equals `(Q48[5]+H48(6))/10`. The exact source six-prefix produces the same target five-prefix; its sixth low digit is nonnegative. The symbolic endpoint `moving_target_fifth_ge_high` retains that low normalization explicitly, so no independent depth-five bit or target digit is chosen.

## Entire C13 fifth18 branch

The existing `Terminal53C13Back` history starts with actual source52 take5=`[13,17,11,13,18]` 和 fixes:

| Phase | Actual five-prefix |
|---|---|
| 51 | `[6,8,15,16,8]` |
| 50 | `[0,17,16,18,9]` |
| 49 | `[10,8,8,9,4]` |

The same history already restricts the source48 fifth coefficient to6 or15. These existing prefix classifications are applied directly.

At width5, the accepted scalar-tail theorem makes this source48 coefficient equal8,14,or2 at offsets0,80,160 respectively. All three conflict with6/15.

At width at least6, the actual sixth coefficient 和 depth-six inlet determine the SAME actual depth-five high carry, which is at most1. For source fifth6 or15, the high digit is at least5. The sixth low digit can only increase the target fifth. Yet the shared actual49 prefix requires that fifth coefficient to be4. This contradiction proves `caps_phase52_c13_eighteen_excluded`, with no phase53 or forward-domain premise.

The earlier stationary50 high-carry orientation is preserved: source high0 和 target high1. The new proof does not apply an inapplicable target-zero obstruction.

## Conditional predecessor consequence

`caps_phase53_six_lower_B_predecessors` combines this exclusion with the existing TwelveBack 和 C4Back results. Under the explicit ordinary premises that target53 third=6 和 fourth≥12, the SAME source52 five-prefix belongs to

`[[13,17,2,13,8],[13,17,2,13,17],[13,17,2,13,18]]`.

The lower12 premise remains explicit. No pending forward classification is imported. These three prefixes are necessary possibilities, with no realization assertion.

## Scope

The package adds two modules 和 five endpoints. Its only new arithmetic is the moving-edge coordinate identity 和 a two-alternative symbolic lower bound. It does not enumerate a new graph or modify a saved table, solver, native payload, constructor, or existing proof source. The actual rows 和 carries remain distinct at all three offsets. P196 is not decided by this result.

<!-- w20-post50-23:start -->

## Changed-only canonical verification

Verification: source `b1388a5bee75b4e02b317659ccc5754b7f4ddf69` against accepted50 publication `eb9eacc82540dba8743515d5a201f7d4bb8c37f7` passed the unchanged canonical verifier for23 new modules,13 groups and70 endpoints. All23 received first official replay. All50 earlier accepted keys and87 authenticated foundation objects remained unchanged; none received a new compilation or replay invocation. The original50 workflow remains recorded as a mathematical/resource pass followed by a maintenance failure, with its separate successful publication recovery retained. Unselected peer objects with earlier receipt-authenticated acceptance retain their actual missing ledger entries; no keys were invented. Twenty-one genuine previously compiled but unreplayed objects were reused; their earlier object-bound compile times were added to first replay, while failed no-object and diagnostic-only costs remain separate retained evidence. Current compile-plus-replay time was measured under one worker,6GiB virtual memory and1200 seconds per module. Historical costs remain attached to the same objects; unknown earlier cost is not reported as zero. Every registered hypothesis remains explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](research/W20Post50Integration/verification.json) | [Source manifest](research/W20Post50Integration/source_manifest.json) | [Object and resource binding](research/W20Post50Integration/cache-binding.json)

<!-- w20-post50-23:end -->
