# Eight head16 incoming rows

Status: SOURCE_ONLY_NOT_RUN. These sources are outside the unchanged fixed49 cohort. The packet contains two modules, three public endpoints, and full input counts 0, 6, and 7. The separate canonical-prefix clock module is a source-only dependency; this packet does not claim its independent or native acceptance.

## Exact scope

The generic caller supplies one admissible source p of width L>=3, emitted head16, and one of eight explicit second/third output pairs. Every supplied predicate remains in the return. No predecessor is selected here and no actual orbit occurrence is asserted.

The late caller supplies the same canonical source at t>=100 and the same target predicates. The existing public late_prefix_mem theorem supplies the original width and original three-column membership. The return keeps the entire generic cover, that membership, and the derived source-clock bound t>=101.

## Symbolic classification

Write low_i=carry p i and high_i=carry p (L-i). Every ordinary call at index1 or2 is preceded by the corresponding strict width fit. The source bounds and binary carries are obtained from the existing admissibility and carry_bounded interfaces.

If the source grows, the exact outer identity is

    16 + 10*low_1 = p(0) + 1,  low_1 = p(0)/10.

With p(0)<=18, low_1 is0 or1. The first case requires p(0)=15 while its quotient is0; the second requires p(0)=25. Both contradict the displayed quotient or bound.

For nongrowth, high_0=0 and the reflected quotient imply p(0)+high_1<10. Hence low_1=0. The exact outer identity becomes16=2*p(0)+high_1 with high_1<=1, forcing p(0)=8 and high_1=0. The next reflected quotient then gives p(1)+high_2<10, hence low_2=0.

The exact second identity is

    output(1) = 2*p(1) + high_2.

Thus second13 has p(1)=6/high_2=1; second8 has p(1)=4/high_2=0; second17 has p(1)=8/high_2=1.

The exact third identities retained in the cover are

    low_3 = p(2)/10,
    high_2 = (p(2)+high_3)/10,
    output(2) + 10*(low_3+high_2) = 2*p(2)+high_3.

The private scalar_rows lemma splits only the eight caller target arms and the two possible low_3 values. Each remaining arithmetic goal has the small numerical context above. It is not a new finite-state census.

| Emitted prefix | Source prefix | low_3 | high_2 | high_3 |
|---|---|---:|---:|---:|
|[16,13,3]|[8,6,11]|1|1|1|
|[16,13,12]|[8,6,16]|1|1|0|
|[16,8,4]|[8,4,2]|0|0|0|
|[16,8,13]|[8,4,6]|0|0|1|
|[16,8,9]|[8,4,4]|0|0|1|
|[16,8,18]|[8,4,9]|0|0|0|
|[16,17,4]|[8,8,12]|1|1|0|
|[16,17,13]|[8,8,16]|1|1|1|

All eight rows retain the actual source, both emitted columns, and the indicated low/reflected carries. The common return also keeps total carry0, nextWidth=L, source head8, low_0=low_1=low_2=high_1=0, and both exact third quotient laws.

## Width and canonical100 mismatch

Every source third in the table differs from8. If L=3, the supplied admissible symmetry at index0 identifies p(0) with p(2), contradicting source head8. Since the original caller supplies L>=3, the result derives L>=4.

The source prefix cannot be[8,8,13]. The first six rows have second6 or4. The last two have second8 with third12 or16. This exact SAME-source conjunction mismatch is retained explicitly; it is not inferred from a different existential witness.

For the late endpoint, a copy of the complete generic cover is decomposed to obtain that mismatch. The original cover is kept for the final return. The public CanonicalThreePrefixClock.prefix_ne_canonical100_clock_after_100 is applied to the unchanged t,L,d,hcan,ht100 and the SAME source mismatch. Its source-only public interface derives101<=t. The generic classification does not need that clock dependency to establish its eight rows.

The numeric prefix [8,8,13] is already supplied by Sprint.Agent01.start8_eq, as confirmed in the root/PI reuse handoff. W8Start/ForwardWalk are outside the currently selected original bindings. The selected new clock source remains e94 unchanged; this packet uses its public SAME-row clock implication and claims no new credit for the numeric prefix. The exact retained helper contract is recorded as a pending source dependency.

## Exactly eight fixed original queries

The separate query module imports the original A124W3Tree unchanged. A bounded source-text walker follows only the eight source triples shown above. All eight return some0, using84 comparison nodes in total; maximum path length12. Complete paths, original data/source identities and the walker are preserved.

The Lean proof splits the eight conjuncts before individual decide +kernel applications. No resource options are increased. Positive table membership causes no pruning and establishes no original-orbit occurrence. Completeness of the incoming rows belongs to the generic symbolic proof, not to the query table.

## Interfaces, conservation, and limits

The generic endpoint has full6 arguments p,L,ha,hL,hhead,htarget. The late endpoint has full7 arguments t,L,d,hcan,ht100,hhead,htarget and concludes whole LateCover together with101<=t. The query endpoint has full0.

The work-in-progress generic source is preserved. Four complete source operations add the explicit clock import, revise the status description, insert the late-cover definition, and append the late theorem. Their ordered forward and reverse applications reproduce both complete source byte strings. The generic theorem and its private proof bodies remain literal.

Author checks authenticate source/audit identities, complete ordered types/applications, all eight displayed recurrence records, exact query paths, fit chronology, SAME-source clock use, whole-cover preservation and default resources. These are source/static checks. No Lean compiler, official checker, original endpoint, archive/object/chunk payload, ref mutation, original proof rebuild or original proof replay was used. Independent source review and native gates remain pending.
