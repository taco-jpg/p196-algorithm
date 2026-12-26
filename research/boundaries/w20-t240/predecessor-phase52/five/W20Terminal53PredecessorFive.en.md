> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/research/checkpoints/494839-predecessor52/five/W20Terminal53PredecessorFive.md). The [preserved original](W20Terminal53PredecessorFive.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# W20 phase53 third bounds and the shared-carry obstruction

Status: PENDING CANONICAL VERIFICATION.

## Formal statements

The package registers two finite endpoints and three actual-cap consumers in `W20ScalarT240.Terminal53PredecessorFive`.

`caps_phase53_third_bounds` assumes the original `capsB width rows = true` and an independent offset `b ∈ {0,80,160}`. It proves that the actual third coefficient at `b+53`, index2, is between1 and 16. Values0 and 17 are therefore excluded without a new peer fourth-coordinate premise.

`caps_phase53_sixteen_fourth_le_nine` uses the same original-cap assumptions. If that actual third coefficient equals16, the same row's actual fourth coefficient, index3, is at most9.

`caps_phase53_third_ne_sixteen_of_lower_bound` additionally assumes the ordinary statement that actual third16 implies actual fourth≥11. It concludes that the actual third differs from16. This additional hypothesis is explicit: the module does not import the pending peer `OuterFourth53` theorem or assert that its hypothesis has already been discharged.

## Shared source and carry argument

The terminal profile supplies one of the seven saved phase52 triples. A four-cell physical edge identifies every possible source of target third16:
`q = [13,8,6]` or `q = [13,17,6]`, with source fourth9 and actual depth4 inlet1.

The fifth source coefficient is then displayed on the SAME actual row `Q`. Its depth5 carry is `highCarry (b+52) Q 5`, not a separately chosen substitute for the old depth4 carry. The existing normalization identity gives

`highCarry (b+52) Q 4 = (Q.getD 4 0 + highCarry (b+52) Q 5) / 10`.

The five-cell partial edge observes `Q.take 5` and the same destination's `take 4`. The source identity becomes `Q.take 5 = Q.take 3 ++ [9,Q.getD 4 0]`. Its actual coefficient bound, binary depth5 inlet bound, and the equation above supply the finite five-cell theorem. The high digit of source fourth9 is zero when the linked depth4 carry is1; the resulting destination fourth is at most9. No target `H53(4)` value is selected or inferred.

Only known exterior ports are transported between offsets. Original rows52/53,132/133,212/213 remain separately indexed throughout.

## Finite accounting and dependencies

`third_information_of_edge` consumes the four-cell checker over seven saved triples, nineteen fourth values, and two inlets:266 cases. It returns both the target bounds and the exact `SourceSixteen` predecessor information.

`fourth_bound_of_edge` uses38 bounded fifth/inlet pairs, checking both source forms in one conjunction. Its premise `(y+c)/10=1` is discharged by the actual carry equation, not assumed as an independent bit choice. The larger2546-record exploration is not a proof input.

The actual adapter reuses `caps_window_partial_edge`, `caps_head_data`, `caps_width_four`, `caps_width_five`, and `Terminal53Caps.caps_offset_terminal_profile`. The short local carry proof is the existing private `JointPhysical.high_carry_step` proof specialized to depth4; its public foundations are `List.drop_eq_getElem_cons` and `norm_append_eq`.

These are necessary conditions on an original cap. Retained prefixes are not claimed to extend to a cap. No constructor input, native query, serializer, or active37-module gate is changed, and P196 is not decided.
