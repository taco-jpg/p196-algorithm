# Actual phase50 cuts and limits of weaker prefix relations

Status: PENDING CANONICAL VERIFICATION.

## Registered scope

This group contains **3 modules / 9 public endpoints**. The canonical sources are `lean/P196/ScalarCapChecks240/Outer51Downstream.lean`, `Outer51DownstreamCaps.lean`, and `Outer51LightLimit.lean` in that same directory. The first two use namespace `W20ScalarT240.PrefixWindow45.Outer51Downstream`; the third uses `W20ScalarT240.Outer51LightLimit`.

The actual-cap consumers require the original `capsB width rows = true` and one independent offset `b = 0 ∨ b = 80 ∨ b = 160`. Existing width bounds supply the required prefixes; no extra outer51, frozen-mask, or row-period premise remains.

| Final cap endpoint | Actual consequence |
| --- | --- |
| `caps_phase50_prefix_exclusions` | Row b+50 cannot begin with `[0,13,5]`, `[0,13,14]`, or `[0,17,10]`. |
| `caps_phase50_third_ne_five` | Row b+50 has third coefficient different from5. |
| `caps_phase49_two_forces_highCarry_zero` | If row b+49 has third coefficient2, that same row's actual high suffix carry after three coefficients is0. |

The claims concerning10 and 14 exclude complete tuples. They do not exclude those third coefficients globally. The conditional carry result does not exclude third coefficient2.

## Actual-row argument and accepted dependency

The core keeps the outer51 premise explicit. The retained relation supplies one same physical source, inward carry, and successor. Edges49 and 50 are nonmoving, so both observed lengths are3.

Each listed bad phase50 source forces its same target's third coefficient to9. Forward50 identifies `[0,13,5]` as its unique source with third coefficient5. A retained49 check then forces carry0 when source third2 has a target whose third differs from5. This is the existing `JointChargeSupport.highCarry (b+49) row 3`, computed from the actual reversed omitted suffix.

The wrapper reuses `OuterThird51.caps_outer_third_ne_nine`. Explicit cases map offsets0/80/160 to Fin3 indices0/1/2, preserving `51+80*k=b+51`. The dependency receipt at [main dd106](https://github.com/taco-jpg/p196-algorithm/blob/dd106cd8c8873e38494b5f844541bc37a31ba803/reports/research/W20ScalarT240OuterThird51/verification.json), for source `721f187bbdb3cd23337a328bdb2890904f0b407d`, records one fresh consumer replay, one accepted unchanged finite module, two audits, and no errors. The five-edge obstruction and its actual-cap lift are reused.

## Two precise limitation witnesses

`retained_third_two_survives_outer51_cut` gives four shared retained edges, all with carry0:

`[10,6,2] → [0,13,4] → [6,4,8] → [13,8,16] → [12,15]`.

Its phase51 third coefficient is8. This necessary-relation witness prevents an unsupported inference excluding phase49 third2.

`phase50_pair_constraints_allow_third_five` checks two literal original partial edges:

`[0,8,5] → [6,8,13]` and `[0,17,5] → [6,8,13]`, at time50 with inward0.

Both source second coefficients belong to the explicit proposed list `[8,13,17]`; the target second belongs to `[4,8]`. Actual head domains hold, source third is5, and target third is13, hence differs from9. Consequently those particular one-edge conditions cannot replace the stronger Forward relation in the global third5 argument. The lists are explicit constraints in this witness, not an additional claim deriving them from caps.

Neither witness asserts an actual cap, deeper temporal compatibility, or a full return.

## Finite accounting and limits

The core reuses40 retained50 records,20 Forward50 rows, and 20 retained49 records, plus four literal memberships and two coefficient facts. The light module adds only two literal source cases, using the original `partialEdgeB`; it introduces no census or new transition table. The nine endpoints include conditional interfaces and limitation witnesses.

The unchanged two-module arguments remain at [checkpoint027fc551](https://github.com/taco-jpg/p196-algorithm/commit/027fc551e01cd4289565fe8fc6b5bd511c1fea85). This continuation adds the third source and extends the registry/report. No accepted cap witness or P196 decision is supplied.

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
