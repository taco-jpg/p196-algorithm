> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/W20Terminal53Predecessor.md). The [preserved original](W20Terminal53Predecessor.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# W20 actual phase52 fourth-coordinate restriction

Status: PENDING CANONICAL VERIFICATION.

## Formal statements

The two modules `Terminal53PredecessorFinite` and `Terminal53Predecessor` register five endpoints in `W20ScalarT240.Terminal53Predecessor`. The finite `fourth_of_next` implication uses a saved phase52 triple `q`, a bounded fourth coefficient `x`, and either binary omitted-tail inlet `c`. If the resulting destination satisfies the accepted phase53 joint second/third predicate, then `x ∈ fourthDomain (q.getD 2 0)`. `fourth_of_edge` derives that same implication from the original partial physical edge. `fourth_exclusions` projects four exclusions from every branch.

The actual consumers `caps_phase52_fourth_relation` and `caps_phase52_fourth_exclusions` assume only `capsB width rows = true` and `b = 0 ∨ b = 80 ∨ b = 160`. They concern the same original row `b+52`: its third coefficient has index2 and its fourth coefficient has index3.

| Actual third coefficient | Necessary actual fourth values |
| --- | --- |
| 2 | 0, 2, 3, 4, 5, 11, 12, 13, 14 |
| 6 | 4, 5, 6, 8, 9, 13, 14, 15, 17, 18 |
| 11 | 0, 2, 3, 4, 5, 9, 11, 12, 13, 14 |
| 15 | 4, 5, 6, 8, 13, 14, 15, 17, 18 |

Thus actual fourth values1,7,10,16 are excluded at rows52,132,212. The conclusion makes no assertion about other phases.

## Argument and finite accounting

The actual adapter obtains width≥4 from `caps_width_four` and the source length from `caps_head_data`. The standard take-successor identity gives exactly
`Q.take 4 = Q.take 3 ++ [Q.getD 3 0]`.
The terminal profile supplies membership of that same `Q.take 3` in `terminalDomain 52`.

The existing `caps_window_partial_edge` gives the moving four-to-three crop, including the exterior high exit and consumed next-head guard. Its inlet is exactly `highCarry (b+52) Q 4`, computed from the original suffix `Q.drop 4` and actual `scalarCarry (b+52)`. Only known exterior ports are transported between the three offsets. The source coefficient bound and binary inlet bound are extracted from this same edge.

The accepted `OuterJoint53To61.caps_pair_domain` applies to the actual destination row `b+53`. Three explicit `Fin 3` instantiations preserve rows53,133,213. Taking its first three coefficients preserves destination indices1 and 2. The finite edge implication then gives the fourth-domain result; the exclusion theorem is a direct projection.

The finite certificate contains one7×19×2 implication check:266 cases. The separately saved arithmetic records contain134 joint-compatible cases, representing67 source four-prefixes with both inlets. The actual adapter adds no table enumeration or physical-edge proof.

## Provenance and limits

The accepted joint consumer is source blob `f8734abc412dcf53a661c10a9d65f5673e7d08f8` on main `1ee8e0cb5c5fd0f4b6820926bdc62013a71bba86`; its finite dependency is blob `e87b3e803799bd8e22b19f89c1aeedf2994145cb`. The terminal-profile composition is the exact `Terminal53Caps` blob `0335387a6cb04b90a835f9f0ae44fd45e23b9c19`.

This is a necessary condition for an original cap, with no constructor-mask hypothesis. It neither selects an inward carry nor proves that a retained prefix extends to a full cap. It provides no cap witness, native serializer correctness, constructor input change, or decision of P196. The package is separate from the frozen37-module gate.
