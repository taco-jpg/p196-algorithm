# SAME head16/head8/head4/head2 fourth-column refinement

Status: SOURCE_ONLY_NOT_RUN. This packet is outside the fixed63 native cohort. It contains two new modules, three public endpoints, and ordered full audits 16 + 5 + 8 = 29. No accepted source or current native control is changed.

## Scope and names

The generic arguments r,p,q,s,a,b denote the same head16, emitted head7, head15, predecessor head8, predecessor head4, and earlier rows, respectively. The map direction is b -> a -> s -> r -> p -> q. The whole exact17 record on r,p,q is retained. The whole incoming covers of s,a,b and all three column maps are retained before the conditional conclusion.

The earlier b row may be in either mode in the retained head4 cover. Only under the existing head7 condition p(2)=17 does the new conclusion force it to be the nongrowing head2 row.

## Exact necessary consequence

Under p(2)=17, the same rows have the first four columns:

| Row | First four columns | Low carry at 3 | Low carry at 4 | Reflected carry at 2 | Reflected carry at 3 | Reflected carry at 4 |
| --- | --- | --- | --- | --- | --- | --- |
| r | [16,8,18,9] | 1 | 1 | 1 | 0 | 0 |
| s | [8,4,9,4] | 0 | 0 | 0 | 0 | 1 |
| a | [4,2,4,12] | 0 | 1 | 0 | 1 | 0 |
| b | [2,1,2,6] | 0 | 0 | 0 | 0 | 0 |

A reflected carry at j means carry(row,width-j), with each row's actual width. The three incoming edges are nongrowing. Their widths coincide, and this common width is at least 9. The exact17 parent also retains p(3)=8 and the entire prior obstruction.

These are necessary same-history restrictions. The packet does not assert that any displayed word occurs on the original orbit, that the finite prefixes are globally impossible, or that an old whole-case count has decreased.

## Reused exact17 result and the width bound

The independently reviewed additive source preserves the earlier generic source and full7 audit literally, and adds a second full7 endpoint with the same caller inputs. Its conclusion under p(2)=17 is p(3)=8, r(3)=9, reflected3(r)=0, and low4(r)=1. Its whole prior refinement supplies r(2)=18, low3(r)=1, reflected2(r)=1, and reflected1(r)=0.

The public fitted carry transition at i=3 gives
reflected3(r) = (r(3) + reflected4(r))/10.
With r(3)=9 and reflected3(r)=0, reflected4(r)=0.

The retained generic cover already gives width>=4. Five exact index aliases then exclude smaller widths:
- width4: reflected1 is low3, contradicting 0 versus 1;
- width5: reflected1 is low4, contradicting 0 versus 1;
- width6: reflected3 is low3;
- width7: reflected3 is low4;
- width8: reflected4 is low4.

This proves width>=9 without any new lookup or finite word search. Every fourth-column equation below is used only after its own source cover establishes fit4.

## Three fourth-cell implications

For each nongrowing source, write N for its fourth column, b for its reflected fourth carry, and K=N/10 for its fourth low carry. The fitted public carry transition and nongrowing emission theorem supply the equations on the same row. Admissibility gives N<=18 and the original public carry bound gives b<=1.

1. The complete head16 cover selects s=[8,4,9] when the same output r has third18. It supplies low3(s)=0 and reflected3(s)=0. The same map and r(3)=9 give
   9 + 10 K = 2N+b, (N+b)/10=0.
   Consequently N=4, b=1, K=0.

2. The complete head8 cover selects a=[4,2,4] when the same output s has third9. It supplies low3(a)=0 and reflected3(a)=1. The same map and s(3)=4 give
   4 + 10(K+1) = 2N+b, (N+b)/10=1.
   Consequently N=12, b=0, K=1.

3. The complete head4 cover selects its nongrowing b=[2,1,2] row when the same output a has second2 and third4. Every growing arm of that whole cover has emitted second4, so it cannot satisfy this particular second2 guard. The nongrowing width equation is combined with the retained nextWidth equality to derive the final equal width. Its same map and a(3)=12 give
   12 + 10 K = 2N+b, (N+b)/10=0.
   Consequently N=6, b=0, K=0.

The three scalar proofs are separate short omega declarations. PI corroborated these three Nat implications symbolically before source review; that collaboration is separately attributed and is not a whole-source independent peer. The source does not repeat any existing three-column classifier.

## SAME-witness actual construction

The immediate parent is the complete selected SixteenFourth actual history. Its same-history record already contains the chosen head16 sPrev, its canonical representation, growing map to the same head7 vPrev, whole late cover, and whole ActualSixteenEightThirteenSeventeenHistory.

The new constructor:
1. copies the complete parent before destructing the copy;
2. applies the exact17 endpoint to the same head16/head7/head15 maps and fourth data;
3. copies the whole actual-head16 history and selects the head8 witness already inside it;
4. derives that witness's current head8 case by projection from its whole source cover;
5. invokes actual_eight_six_four_eight_history exactly once on that identical canonical head8 witness, using its retained clock>=101 to satisfy caller100;
6. copies the complete returned history before selecting its head4 and earlier witnesses;
7. transports only the explicit equal-width equations to instantiate the generic fourth refinement;
8. returns every old witness, whole history, membership, cover, mode alternative, and all-column map, together with the new same-history data.

There is no new previous_columns invocation in this module and no identification of separate existential outputs. The full actual-head8 result remains in the conclusion. Its head4 and earlier witnesses preserve both modes of the original head4 cover; only the guarded fourth consequence selects nongrowth.

All clocks are the literal nested predecessor clocks from those selected public histories. The head8 constructor's existing 103/102/101 conclusions are retained through its whole result and the explicit head4/earlier fields. The local full5 caller still takes t,V,p,104<=t, and the original whole caller. The original full8 caller still takes t,L,W,d,e,g,110<=t, and the original StrongFour caller. No new clock or terminal premise is added to either input list.

The local terminal context remains a conclusion-side implication. The original full8 path supplies that context through the complete retained original parent. All original nongrowing/growing p and head9 alternatives remain intact.

## Exact conservation and verification limits

The saved conservation artifact records:
- 16 complete actual-source substitutions with exact forward and reverse reconstruction;
- 16 predicate operations restoring the five immediate-parent definitions;
- 21 proof operations restoring the four retained local/activation/public proof blocks;
- 6 constructor operations restoring the old same-history constructor;
- 5 audit substitutions restoring the complete parent full5/full8 audit.

The generic source is reconstructed from five exact authored blocks. All four selected source/audit blobs have complete Git, byte-count, and SHA256 readbacks. Their complete ordered public types and qualified axiom queries are included in the contract.

The existing Foundation, incoming classifiers, actual constructors, and previous independent peers are reused with explicit pins and authorship. The source-only exact17 and incoming/actual suppliers are not relabeled as native accepted. The old obstruction/actual independent40 and exact17 independent34 remain distinct from the new peer, which is pending.

The sources keep autoImplicit=false and Elab.async=false. Default resource limits are unchanged. No native compiler, official checker, imported audit, original log endpoint, opaque archive/object/chunk, new table query, census, or reference mutation was used for this packet.
