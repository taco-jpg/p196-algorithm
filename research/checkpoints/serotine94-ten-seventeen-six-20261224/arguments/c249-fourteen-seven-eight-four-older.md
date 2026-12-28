# Four older steps into [14,7,8]

Status: SOURCE_ONLY_NOT_RUN. This packet is a generic necessary refinement; it does not assert actual196 occurrence or a contradiction.

## Exact caller and retained output

The full19 caller supplies five words a,b,c,d,e, their five widths, admissibility of b,c,d,e, the four SAME maps e->d->c->b->a, and Prefix a LA 14 7 8. It adds no fourth-column, width, carry, clock, canonical or extra-edge assumption. The result retains all nine proposition-valued caller fields and the complete derived modes, widths, prefixes and ports in33 fields.

Write A=carry d(LD-1), B=carry d(LD-2), C=carry d(LD-3). A,B,C are independent bounded bits in the conclusion; they are not the earlier head11 target-branch labels.

| Word | Prefix | Mode toward its target | Low1/2/3 | Reflected1/2/3 |
| --- | --- | --- | --- | --- |
| b | [7,3,14] | nongrowing | 0,0,1 | 0,1,0 |
| c | [3,11,16] | nongrowing | 0,1,1 | 1,1,1 |
| d | [12,8+9A,8+9B] | growing | 1,A,B | A,B,C |
| e | [6,4+4A,4+10A+4B] | nongrowing | 0,0,A | 0,A,B |

The widths satisfy LA=LB=LC=LD+1 and LD=LE. All five widths are at least4. The e prefixes are[6,4,4],[6,4,8],[6,8,14],[6,8,18]; C remains free.

## Mathematical argument

1. Head14 cannot be emitted in growth. The accepted even inverse and the next two nongrowing equations give b=[7,3,14] with low001/high010.
2. A nongrowing c gives[3,11,16] with low011/high111. A growing c would have head16 and a reflected first digit at least6, contradicting the target second3.
3. If d were nongrowing, its first two coefficients would be1,15. The SAME supplied e->d would then contradict the accepted public head1-second<=10 bound. Thus d grows. Its first two growing equations give12 and8+9A with low1=1,low2=A.
4. The new isolated growing-third scalar preserves B=(X+C)/10 and16=(X+A)%10+(8+9A+B)%10. Under the coefficient/bit bounds it gives X=8+9B and low3=B. All eight A/B/C bit triples survive the scalar equations; no A<=B condition is introduced.
5. The immediate predecessor e cannot grow into head12. Its nongrowth gives equal widths before index1 or2 is used. The accepted even inverse and literal second scalar give6,4+4A, low1=low2=high1=0, high2=A.
6. The isolated final scalar A=(X+H)/10 and8+9B=X%10+(X+H)%10 gives X=4+10A+4B,low3=A,H=B. All four A/B pairs are retained.

The equality-sensitive width point in step5 is deliberate: when A=B, the target second and third coefficients coincide, so the neighboring9/18 profile's distinctness-width proof is not used. Source positivity supports index0; mode and width equality then supply source fit3. The final fit4 comes from the already established dFit4 and the SAME equal-width edge.

## Exact reuse and conservation

The module imports only the accepted ThreeElevenFifteenSixOlderIncoming18379 provider. Its minimal closure has5 project nodes and5 edges, with4 whole original records and Std external. Ten called public APIs and eight definitions are embedded with exact complete declarations. The target-only accepted18379 receipt and unchanged full8/12/5 audit are retained; there is no original acquisition or accepted recompile/replay.

The complete source-only donors a417 (root's earlier fixed-fourth four-edge proof) and26cbb (VR's neighboring12[8/17][9/18] classifier) are separately preserved. Three private helpers are literal. Four transformed blocks have11+11+6+7=35 exact forward/inverse spans. The two isolated scalars, result definitions and full19 composition are new BP work. No existing theorem or source file is modified.

A bounded scan of22 exact saved source records found neighboring APIs but no exact1478,31116 or12[8/17][8/17] public supplier in that set. This is not a repository-wide absence claim. Root owns actual canonical composition and the other B1 branches.

## Verification and limits

The exact full19 audit,105 authored structural/API/conservation checks and17 authored source assessments are packaged with a deterministic reproduction recipe. Small bounded scalar checks corroborate the isolated Nat equations only; they do not enumerate words or prove occurrence. Genuine new source/API review and native elaboration/performance remain pending. The four prefix possibilities are necessary alternatives, not asserted witnesses. The active native cohort, controls, refs and original custody remain unchanged.
