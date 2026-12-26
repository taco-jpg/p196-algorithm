> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/c13-back/REPORT.md). The [preserved original](REPORT.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Actual C13 predecessor history

Status: PENDING CANONICAL VERIFICATION

## Fixed actual history

The two `Terminal53C13Back` modules retain the original `capsB` predicate and separate offsets0/80/160. The explicit starting hypothesis is source52 take5=`[13,17,11,13,18]`; no target lower bound or forward fourth-domain classification is assumed.

The same original51→52,50→51,49→50 edges imply:

| Original phase | Actual take5 | Actual depth-five high carry |
|---|---|---:|
| 51 | `[6,8,15,16,8]` | 1 |
| 50 | `[0,17,16,18,9]` | 0 |
| 49 | `[10,8,8,9,4]` | 1 |

Phase49 high carry at depth4 is0. Phase50 low carry at depth5 is1. Thus the stationary50 edge has source low/high bits1/0 but target high bit1 at the same depth. It does not satisfy the target-zero hypothesis of the stationary zero-case obstruction. The theorem records this orientation explicitly.

The phase50 inference directly reuses `Terminal53TwelveBack.phase50_small_fifth_source`. The phase51 and phase49 inverses use symbolic arithmetic over the existing terminal triples.

## Earlier48 restriction

The same actual48→49 edge gives six necessary phase48 five-prefixes:

`[7,3,14,12,6]`, `[7,3,14,12,15]`, `[7,12,5,3,6]`, `[7,12,5,3,15]`, `[7,12,5,12,6]`, `[7,12,5,12,15]`.

The middle four-prefix `[7,12,5,3]` must initially remain. The closed theorem `phase48_third_branch_example` checks its existing terminal-domain membership and the literal partial edge `[7,12,5,3,6]→[10,8,8,9]` with inlet0. It is a partial-edge example, not an actual-cap witness.

Shared47→48 then forces that particular phase48 prefix to have predecessor47 `[13,5,12,11,2]`. The consumer reuses `Terminal48Back.caps_phase47_small_fifth_excluded`, whose preceding46 output bound rules this out. No46 case proof is copied. The final `caps_phase48_c13_refined_predecessors` consequently retains five necessary candidates, removing only `[7,12,5,3,6]` from the six-entry list.

## Verification scope

The finite proofs inspect existing7/8/31/22-row domain declarations with later coefficients and inlets symbolic:68 existing-row cases, plus one closed partial-edge example. They create no new domain table or prefix census. Actual adapters reconstruct the same row prefixes and use their actual omitted-suffix carries.

All nine endpoints require canonical compilation, official replay, and allowed-axiom acceptance. Remaining branches are not claimed realizable or impossible. This package sharpens the C13 history but does not eliminate the entire branch or decide P196.
