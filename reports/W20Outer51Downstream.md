# Actual phase50 cuts 和 limits of weaker prefix relations

Status: Lean-verified for this exact changed-source cohort (37 modules / 105 endpoints); original canonical run passed all mathematical and resource checks; publication-only maintenance passed.

## Registered scope

This group contains **3 modules / 9 public endpoints**. The canonical sources are `lean/P196/W20ScalarT240/Outer51Downstream.lean`, `Outer51DownstreamCaps.lean`, 和 `Outer51LightLimit.lean` in that same directory. The first two use namespace `W20ScalarT240.PrefixWindow45.Outer51Downstream`; the third uses `W20ScalarT240.Outer51LightLimit`.

The actual-cap consumers require the original `capsB width rows = true` 和 one independent offset `b = 0 ∨ b = 80 ∨ b = 160`. Existing width bounds supply the required prefixes; no extra outer51, frozen-mask, or row-period premise remains.

| Final cap endpoint | Actual consequence |
| --- | --- |
| `caps_phase50_prefix_exclusions` | Row b+50 cannot begin with `[0,13,5]`, `[0,13,14]`, or `[0,17,10]`. |
| `caps_phase50_third_ne_five` | Row b+50 has third coefficient different from5. |
| `caps_phase49_two_forces_highCarry_zero` | If row b+49 has third coefficient2, that same row's actual high suffix carry after three coefficients is0. |

The claims concerning10 和14 exclude complete tuples. They do not exclude those third coefficients globally. The conditional carry result does not exclude third coefficient2.

## Actual-row argument 和 accepted dependency

The core keeps the outer51 premise explicit. The retained relation supplies one same physical source, inward carry, 和 successor. Edges49 和50 are nonmoving, so both observed lengths are3.

Each listed bad phase50 source forces its same target's third coefficient to9. Forward50 identifies `[0,13,5]` as its unique source with third coefficient5. A retained49 check then forces carry0 when source third2 has a target whose third differs from5. This is the existing `JointChargeSupport.highCarry (b+49) row 3`, computed from the actual reversed omitted suffix.

The wrapper reuses `OuterThird51.caps_outer_third_ne_nine`. Explicit cases map offsets0/80/160 to Fin3 indices0/1/2, preserving `51+80*k=b+51`. The dependency receipt at [main dd106](https://github.com/taco-jpg/p196-algorithm/blob/dd106cd8c8873e38494b5f844541bc37a31ba803/reports/research/W20ScalarT240OuterThird51/verification.json), for source `721f187bbdb3cd23337a328bdb2890904f0b407d`, records one fresh consumer replay, one accepted unchanged finite module, two audits, 和 no errors. The five-edge obstruction 和 its actual-cap lift are reused.

## Two precise limitation witnesses

`retained_third_two_survives_outer51_cut` gives four shared retained edges, all with carry0:

`[10,6,2] → [0,13,4] → [6,4,8] → [13,8,16] → [12,15]`.

Its phase51 third coefficient is8. This necessary-relation witness prevents an unsupported inference excluding phase49 third2.

`phase50_pair_constraints_allow_third_five` checks two literal original partial edges:

`[0,8,5] → [6,8,13]` 和 `[0,17,5] → [6,8,13]`, at time50 with inward0.

Both source second coefficients belong to the explicit proposed list `[8,13,17]`; the target second belongs to `[4,8]`. Actual head domains hold, source third is5, 和 target third is13, hence differs from9. Consequently those particular one-edge conditions cannot replace the stronger Forward relation in the global third5 argument. The lists are explicit constraints in this witness, not an additional claim deriving them from caps.

Neither witness asserts an actual cap, deeper temporal compatibility, or a full return.

## Finite accounting 和 limits

The core reuses40 retained50 records,20 Forward50 rows, 和20 retained49 records, plus four literal memberships 和 two coefficient facts. The light module adds only two literal source cases, using the original `partialEdgeB`; it introduces no census or new transition table. The nine endpoints include conditional interfaces 和 limitation witnesses.

The unchanged two-module arguments remain at [checkpoint027fc551](https://github.com/taco-jpg/p196-algorithm/commit/027fc551e01cd4289565fe8fc6b5bd511c1fea85). This continuation adds the third source 和 extends the registry/report. No accepted cap witness or P196 decision is supplied.

<!-- accepted37-publication-start -->

## Accepted mathematical evidence and publication recovery

Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 selected builds,35 fresh official kernel replays,2 exact-key reuses, and105 endpoint axiom audits. Every observed axiom was allowed. The cumulative compile-plus-replay limit was met for each new object; the largest recorded total was640.578810531 seconds. The original Actions run51600787017 remains recorded as failed because its later repository-reference maintenance step failed. No proof is rerun by this publication recovery.

[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · [Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · [Publication recovery](research/W20DownstreamPublication/publication.json)

The lower-level Terminal53 profile/discharge APIs retain their stated premises; the accepted Terminal53Caps endpoints use the separately accepted original-cap boundary theorem. No cap witness or P196 decision is asserted by this cohort.

<!-- accepted37-publication-end -->
