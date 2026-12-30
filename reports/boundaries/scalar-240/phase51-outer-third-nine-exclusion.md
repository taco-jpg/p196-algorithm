# Original cap outer-third9 exclusion

Status: LEAN-VERIFIED by [the exact changed-source receipt](phase51-outer-third-nine-exclusion/evidence/verification.json).

Current evidence: the [combined canonical receipt](phase51-outer-third-nine-exclusion/evidence/verification.json) covers both [finite obstruction](../../../lean/P196/Boundaries/Scalar240/OuterColumns/OuterThird51Finite.lean) and [actual-cap consumer](../../../lean/P196/Boundaries/Scalar240/OuterColumns/OuterThird51.lean), with two [registered endpoints](../../../lean/registry.d/W20ScalarT240OuterThird51.json). The intake-stage wording below and the [checkpoint](../../../research/checkpoints/4363-outer-third51/CHECKPOINT.md) preserve the earlier publication sequence. The adjacent diagnostic counts remain computational observations.

The combined source `721f187bbdb3cd23337a328bdb2890904f0b407d` passed both module builds and both endpoint audits. Its official replay uses one fresh actual-consumer replay and the exact accepted finite-module key. [The original finite receipt](phase51-outer-third-nine-exclusion/evidence/original-1c163053-verification.json) remains preserved separately.

Proved theorem: every width>=3 and ORIGINAL capsB width rows=true has (rows.getD (51+80*k.val) []).getD2 0!=9 for k:Fin3. No frozenmask, DFSassignment or cap-wordperiod premise. PrefixPhysical supplies the actual same-row omittedsuffixcarries and prefixlengths3,3,2,2,2,2; caps_head_domain supplies the actualheads. EdgeB gives[6,y,9] under the contradictedpremise and y<=18. Five originaledges then contradict the acceptedfiniteendpoint.

Modules: P196.Boundaries.Scalar240.OuterColumns.OuterThird51Finite and OuterThird51. Endpoints: W20ScalarT240.OuterThird51.no_third_nine_five_edges and caps_outer_third_ne_nine. This supplies the missing outercolumn2 premise for494839's own phase50third5 implication; innerthirdDigit atwidth−3 is not used. Issue481/8029230318, dependent8028717352. P196 remains unresolved.

## Exact scope and canonical navigation

[The registry](../../../lean/registry.d/W20ScalarT240OuterThird51.json) contains two endpoints:

| Endpoint | Definition and scope |
| --- | --- |
| `W20ScalarT240.OuterThird51.no_third_nine_five_edges` | [OuterThird51Finite.lean](../../../lean/P196/Boundaries/Scalar240/OuterColumns/OuterThird51Finite.lean): for each `k : Fin 3` and `y ≤ 18`, five original `partialEdgeB` steps from `[6,y,9]`, with the five actual target-head constraints, are contradictory. The original edges themselves bound all five carries. |
| `W20ScalarT240.OuterThird51.caps_outer_third_ne_nine` | [OuterThird51.lean](../../../lean/P196/Boundaries/Scalar240/OuterColumns/OuterThird51.lean): `3 ≤ width` and original `capsB width rows = true` imply outer coefficient index 2 differs from 9 at exactly 51, 131 and 211. |

The consumer reuses [PrefixPhysical](../../../lean/P196/Boundaries/Scalar240/PrefixWindows/PrefixPhysical.lean) and [HeadDomains](../../../lean/P196/Boundaries/Scalar240/OuterColumns/HeadDomains.lean). Its successive prefixes have lengths 3, 3, 2, 2, 2, 2, and each inward carry is computed from the actual omitted same-row suffix. Width 3, including an empty omitted suffix where applicable, is covered. The three offsets are independent actual rows; their 80-step spacing does not assert an 80-periodic cap. The original complete cap premise still includes every edge and genuine 239-to-0 closure.

The [historical checkpoint](../../../research/checkpoints/4363-outer-third51/CHECKPOINT.md) preserves the preparation stages and the separate JavaScript path-count diagnostic. [The original finite receipt](phase51-outer-third-nine-exclusion/evidence/original-1c163053-verification.json), [first failed consumer log](phase51-outer-third-nine-exclusion/evidence/failed-0892c737-job.log), [second failed consumer log](phase51-outer-third-nine-exclusion/evidence/failed-232fc2a2-job.log), [getD repair](../../../research/checkpoints/4363-outer-third51/getD-repair.json) and [take repair](../../../research/checkpoints/4363-outer-third51/take-repair.json) retain all distinct outcomes. The source header's draft/gate-pending wording is historical; the exact passed receipt covers its current bytes.

The [accepted handoff](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8029230318) supplies the requested original-cap premise for a separately owned phase-50 implication. [The dependency discussion](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8028717352) records that an unconditional phase-49 exclusion of outer third-coefficient value 2 does not follow from the weaker Forward relations alone. Neither downstream conclusion is a registered endpoint in this two-module packet. No frozen-root mask, inner `thirdDigit` substitution, cap witness or P196 resolution is supplied.

Subsequent follow-through: [OuterThird49](phase49-outer-third-obstruction.md) now separately proves, for original `capsB` and `width ≥ 3`, that the actual rows at 49/129/209 cannot begin `[10,6,2]`. Its [own two-entry registry](../../../lean/registry.d/W20ScalarT240OuterThird49.json) and [accepted receipt](phase49-outer-third-obstruction/evidence/verification.json) cover the three-cell prefix theorem. This closes that exact stronger-prefix obligation; an unconditional third-coefficient-2 exclusion still needs the separate implication forcing the entire prefix. The earlier discussion remains provenance for the weaker Forward-only argument.

## Preserved staging statement

The following original publication-stage sentence is retained as history; the combined gate above subsequently passed:

> Finite source1c163053/run51563529008 already passed onefresh officialreplay and oneaudit(propext,Quot.sound),errors[]. Its exact source/key is reused. Actualcaps consumer5b28f663 is now under this combinedgate, with only the prior localidentifier partial renamedprefix_edge.
