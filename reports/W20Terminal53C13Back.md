# Actual C13 predecessor history

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

## Fixed actual history

The two `Terminal53C13Back` modules retain the original `capsB` predicate 和 separate offsets0/80/160. The explicit starting hypothesis is source52 take5=`[13,17,11,13,18]`; no target lower bound or forward fourth-domain classification is assumed.

The same original51→52,50→51,49→50 edges imply:

| Original phase | Actual take5 | Actual depth-five high carry |
|---|---|---:|
| 51 | `[6,8,15,16,8]` | 1 |
| 50 | `[0,17,16,18,9]` | 0 |
| 49 | `[10,8,8,9,4]` | 1 |

Phase49 high carry at depth4 is0. Phase50 low carry at depth5 is1. Thus the stationary50 edge has source low/high bits1/0 but target high bit1 at the same depth. It does not satisfy the target-zero hypothesis of the stationary zero-case obstruction. The theorem records this orientation explicitly.

The phase50 inference directly reuses `Terminal53TwelveBack.phase50_small_fifth_source`. The phase51 和 phase49 inverses use symbolic arithmetic over the existing terminal triples.

## Earlier48 restriction

The same actual48→49 edge gives six necessary phase48 five-prefixes:

`[7,3,14,12,6]`, `[7,3,14,12,15]`, `[7,12,5,3,6]`, `[7,12,5,3,15]`, `[7,12,5,12,6]`, `[7,12,5,12,15]`.

The middle four-prefix `[7,12,5,3]` must initially remain. The closed theorem `phase48_third_branch_example` checks its existing terminal-domain membership 和 the literal partial edge `[7,12,5,3,6]→[10,8,8,9]` with inlet0. It is a partial-edge example, not an actual-cap witness.

Shared47→48 then forces that particular phase48 prefix to have predecessor47 `[13,5,12,11,2]`. The consumer reuses `Terminal48Back.caps_phase47_small_fifth_excluded`, whose preceding46 output bound rules this out. No46 case proof is copied. The final `caps_phase48_c13_refined_predecessors` consequently retains five necessary candidates, removing only `[7,12,5,3,6]` from the six-entry list.

## Verification scope

The finite proofs inspect existing7/8/31/22-row domain declarations with later coefficients 和 inlets symbolic:68 existing-row cases, plus one closed partial-edge example. They create no new domain table or prefix census. Actual adapters reconstruct the same row prefixes 和 use their actual omitted-suffix carries.

All nine endpoints require canonical compilation, official replay, 和 allowed-axiom acceptance. Remaining branches are not claimed realizable or impossible. This package sharpens the C13 history but does not eliminate the entire branch or decide P196.

<!-- w20-post50-23:start -->

## Changed-only canonical verification

Verification: source `b1388a5bee75b4e02b317659ccc5754b7f4ddf69` against accepted50 publication `eb9eacc82540dba8743515d5a201f7d4bb8c37f7` passed the unchanged canonical verifier for23 new modules,13 groups and70 endpoints. All23 received first official replay. All50 earlier accepted keys and87 authenticated foundation objects remained unchanged; none received a new compilation or replay invocation. The original50 workflow remains recorded as a mathematical/resource pass followed by a maintenance failure, with its separate successful publication recovery retained. Unselected peer objects with earlier receipt-authenticated acceptance retain their actual missing ledger entries; no keys were invented. Twenty-one genuine previously compiled but unreplayed objects were reused; their earlier object-bound compile times were added to first replay, while failed no-object and diagnostic-only costs remain separate retained evidence. Current compile-plus-replay time was measured under one worker,6GiB virtual memory and1200 seconds per module. Historical costs remain attached to the same objects; unknown earlier cost is not reported as zero. Every registered hypothesis remains explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](research/W20Post50Integration/verification.json) | [Source manifest](research/W20Post50Integration/source_manifest.json) | [Object and resource binding](research/W20Post50Integration/cache-binding.json)

<!-- w20-post50-23:end -->
