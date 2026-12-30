# W20 phase53 third bounds and the shared-carry obstruction

Status: LEAN-VERIFIED for the registered endpoints and their stated hypotheses.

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

<!-- w20-predecessor-integration:start -->

## Canonical predecessor integration

Verification: source `a7842ebfc74bd383b390c66d07fd2092c1526cfc` against main `f53d96cfc8711d27bf2c3088667bcd0af26a66ed` passed the unchanged canonical gate for 50 selected modules, 19 groups and 133 endpoints. 40 modules reused exact previously accepted object keys; 10 received fresh official replay. The37 prior module keys remain byte-identical. Their original mathematical run remains a whole-run failure followed by a separately successful maintenance publication. Thirteen additional selected source modules supply the additional28 endpoints; the independently accepted MovingNineTail leaf is retained with its actual saved object, ledger and resource provenance. The two Ports modules retain the exact keys authenticated by their original passed canonical receipt and actual objects; their original serialized ledger was unavailable and is not claimed to have been archived. Their later maintenance failure remains explicit. Two unchanged peer dependencies retain their exact original accepted object keys; no replay-ledger entries were synthesized for them. Current recognized compilation/replay invocations ran under one worker and6GiB virtual memory. Known prior-plus-failed-attempt-plus-current per-module costs satisfied the1200-second resource bound. The exact failed run51629277338 remains failed; its seven compiled fresh objects were restored as unaccepted and received their first official replays here, while three missing objects were built after the two reviewed proof-body repairs. All84 matching restored object identities and their measured failed-attempt costs were retained. Costs from failed sources without reusable objects remain separate history. Ports prior costs are conservative32-second and17-second bounds from the original complete log; that historical run used an8GiB limit, and its exact per-module replay time and replay RSS remain unknown. Two historical exact-key reuses retain explicitly unresolved earlier cost and received no new invocation; no zero lifetime cost is claimed. The predecessor-five no16 endpoint retains its explicit fourth-coordinate lower-bound premise. The unconditional endpoints remain limited to their exact stated bounds. All registered hypotheses remain explicit. No cap witness or P196 resolution is asserted.

[Canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Source manifest](../../research/W20PredecessorIntegration/source_manifest.json) · [Actual cache binding](../../research/W20PredecessorIntegration/cache-binding.json)

<!-- w20-predecessor-integration:end -->

<!-- accepted50-publication:start -->

## Original accepted50 evidence and metadata recovery

The original source a7842ebfc74bd383b390c66d07fd2092c1526cfc passed the unchanged canonical mathematical gate for 50 modules, 19 groups, and 133 endpoints, with 40 prior accepted-key reuses and 10 first official replays. Its resource gate also passed. Original run 51635424665 remains a whole-run failure because the later Ports checkpoint report-path audit failed. This separate publication-only maintenance is passed. No Lean compilation, kernel replay, or verifier run is repeated here.

The report's canonical integration text was regenerated with the exact original report formatter and authenticated raw receipts, because the original artifact did not include the generated Markdown reports. All original proof, resource, archive, and serialized-ledger bytes are preserved separately. The full87 closure keeps its original pre-acceptance partial-artifact label. No cap witness or P196 resolution is asserted.

[Original canonical receipt](../../research/W20PredecessorIntegration/verification.json) · [Original resources](../../research/W20PredecessorIntegration/resource-monitor.json) · [Publication recovery](../../research/W20Accepted50Publication/publication.json)

<!-- accepted50-publication:end -->
