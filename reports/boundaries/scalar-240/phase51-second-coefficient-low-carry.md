# Phase51 second coefficient and actual low carry

Status: PENDING. Source is complete; canonical compilation, official kernel replay and endpoint axiom audit remain pending.

This group contains **1 module / 2 public endpoints** in
`lean/P196/ScalarCapChecks240/OuterSecond51.lean`.

| Public endpoint under W20ScalarT240.OuterSecond51 | Exact scope |
| --- | --- |
| `second_carry_of_forward51` | For Q in the existing Forward51 domain, Q[2] != 9, and inlet <= 1, Q[1] = 4 + 4 * (norm Q inlet).2. |
| `caps_phase51_second_lowCarry` | For the original capsB predicate and b in {0,80,160}, actual row[b+51][1] = 4 + 4 * actual lowCarry(b+51,row[b+51],3). |

## Argument and reuse

The already accepted Forward51 list has 17 three-coefficient prefixes.
The separately accepted `OuterThird51.caps_outer_third_ne_nine` removes
the two prefixes whose third coefficient is 9. The source filters that
existing list; it does not copy or regenerate a prefix table.

For the remaining 15 prefixes, the second coefficient is 4 with third
coefficient 3..8, or it is 8 with third coefficient 10..18. A binary low
inlet produces no carry through the first coefficient 6 or the second
coefficient 4/8. The carry after the third coefficient is consequently 0
or 1 in exactly the required branch. The small Lean decision checks these
30 existing prefix/inlet combinations.

The actual-cap consumer uses `caps_offset_forward_profile` and derives its
width condition from `caps_width_four`. It instantiates the existing
outer51 theorem separately at Fin3 values 0,1,2. The actual low inlet remains
`leftLow (b+51) (cut (b+51))`; only its established binary bound is used.
Existing take/getD lemmas transfer the same row's second and third values.

The resulting equality retains the correlation between the second coefficient
and the actual low carry after three coefficients. It imposes no frozen domain,
chosen inward carry, or identification of rows across laps.

## Accepted dependencies and limits

Forward51 and WidthFour are bound to accepted profile source
`e3daa7fa3883510d57441a65b93c2f9e4057f73a`, with receipt retained at
`9d3abb0ab89f5ca88b57d07e4562769aa259aaaf` under
`reports/research/W20PrefixWindow45/verification.json`.
The outer51 consumer is accepted source
`721f187bbdb3cd23337a328bdb2890904f0b407d`, published at
`dd106cd8c8873e38494b5f844541bc37a31ba803`.
The dependency manifest records exact source hashes and accepted keys.

This is a necessary actual-cap relation. It supplies no full cap, ordinary
Lychrel witness, or P196 resolution. No serializer, native clause, constructor,
propagation control, or new prefix census accompanies this module.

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
