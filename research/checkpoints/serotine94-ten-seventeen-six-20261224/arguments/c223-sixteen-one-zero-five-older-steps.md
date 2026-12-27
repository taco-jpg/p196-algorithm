# Five older steps exclude the growing second-one prefix

## Selected public results

This packet contains two new source modules with two public endpoints: full6 one_zero_third_lower and full23 physical_five_older_steps_no_sixteen_one_zero. Both are source-only; no Lean elaboration, native replay, resource measurement, or original acceptance has been performed.

The full6 statement has exactly p, L, admissibility, source width at least3, emitted head1, and emitted second0. It concludes that the emitted third coefficient is at least9.

The full23 physical statement has six words c,e,f,g,h,i; their six widths; admissibility of the five predecessor words e,f,g,h,i; the five literal steps e→c, f→e, g→f, h→g, i→h; and Prefix c LC16 1 0. It concludes False. There is no actual-orbit hypothesis, extra caller fit, independent prefix lookup, or hidden additional predecessor.

## First-three inverse chain

The exact same five edges give this chain, with the displayed four inversions all nongrowing:

| Target | Identical selected source | Low carries1,2,3 | Reflected carries1,2,3 |
| --- | --- | --- | --- |
| c=[16,1,0] | e=[8,0,10] | 0,0,1 | 0,1,0 |
| e=[8,0,10] | f=[4,0,5] | 0,0,0 | 0,0,0 |
| f=[4,0,5] | g=[2,0,2] | 0,0,0 | 0,0,1 |
| g=[2,0,2] | h=[1,0,1] | 0,0,0 | 0,0,0 |

The public theorem does not claim arbitrary realizability of any intermediate row. Its proof only transfers prefixes along the supplied maps. The fifth supplied edge i→h is contradictory.

The first target [16,1,0] uses the existing input_width_ge_four theorem, since its first and second coefficients both differ from its third. Thus LE>=4 is derived before the source's third equation. The output head16 cannot come from growth: the exact outer law together with low1=floor(sourceHead/10) would require remainder15. The accepted even_no_overflow_inverse gives source head8 and zero first carries. The odd second equation then gives source second0, low2=0 and high2=1. Its third-zero equation gives source third10, low3=1 and high3=0.

For the other three inversions, a growing output with second0 has a reflected outer digit equal to zero, by the accepted DecimalZeroGap.next_zero_overflow. Its high quotient is one, so sourceHead+high1=10. Therefore source head is9 or10. The outer output is respectively10 or1; neither is a head in2..8. This proves the required nongrowth mode without assuming it. The public even inverse is then reused at every even column. The only odd remaining third is output5, whose exact zero-high quotient equation gives source third2 and reflected carry1.

## Terminal head1/second0 lower bound

Nongrowth would have output head at least2 by the accepted no_overflow_outer_ge_two, so head1 forces growth. The outer law, positive source head and bounded first carry give source head10 and low1=1. The accepted zero-emission theorem gives zero remainder at source index1, hence source second9 and low2=1.

The exact second growing-column law gives high1=0. The reflected quotient at that source column then gives high2=0. At the third column the same low/high quotient laws and growing emission reduce to

    K = (X + 1) / 10
    0 = (X + H) / 10
    Y + 10*K = X + 10.

The high quotient gives X<=9. For X<=8, K=0 and Y>=10. Otherwise X=9, K=1 and Y=9. Hence Y>=9. The same i→h map has h third1, which contradicts this bound.

All symbolic scalar cases are exact constant-divisor arithmetic, not a finite prefix census or table lookup. Existing public carry, zero-emission, width-fit and even-inverse theorems are called directly.

## Width and identity discipline

The first inverse retains its nongrowth width equality LC=LE. Each subsequent inverse retains LE=LF, LF=LG or LG=LH, respectively. The first derived LE>=4 therefore supplies each later target fit>=4. Before each physical map or source third equation, the relevant fit is either this retained equality or the generic nextWidth split. For the final i→h edge, LH>=4 and nextWidth i LI∈{LI,LI+1} imply LI>=3, exactly the full6 lower-bound premise.

No identity is replaced by a separately chosen word. Every map is the corresponding original function argument; all five predecessor admissibilities and all six widths remain explicit in the full23 public type and full audit.

## Actual-history boundary

The existing reviewed actual growing-sibling packet1bda78a0 retains only the oldest e→c edge. It must not be used as though f→e, g→f, h→g and i→h were already fields.

PI's bounded projection check identifies the actual clock route: GrowingThirteenOldestIncomingData retains GrowingThirteenOlderIncomingData, including LA>=9 and the growing a width. Together with the same a→u width equality this gives LU>=10. The retained actual inequality2*LU<=t+7 yields t>=13, stronger than the t>=8 needed to construct the five older edges into c. This is an available transport obligation, not a completed actual theorem in this packet. Four additional canonical predecessors must still be chosen exactly once and attached with the existing public canonical/physical-step APIs, while preserving the whole current actual record.

The current physical theorem makes no assertion of actual occurrence or unconditional actual exclusion.

## Reuse check and dependencies

The bounded check covered the complete current58 source records, the authenticated Foundation/PrefixObstruction/PhysicalTransport sources, and the saved default searches for the exact one-zero and intermediate prefixes. No exact public head1/second0⇒third>=9 endpoint was found in that scope. This is not a repository-wide absence claim.

OverflowEntryPrefix's public theorem also needs emitted fourth0, which is absent here. FixedBarrier has an opposed-cap caller and a different exact prefix. Those sources are not selected, and their resource settings are not adopted. The existing no_overflow_outer_ge_two, even_no_overflow_inverse and DecimalZeroGap.next_zero_overflow are reused directly. PI separately corroborated that interface boundary and the clock projection; no source peer is inferred from that bounded assistance.

The closed source graph has five project nodes and five project edges plus Std: the exact historical Foundation, PrefixObstruction and PhysicalTransport records, followed by OneZeroThirdLower and SixteenOneZeroFiveOlderSteps. All three old dependency records remain byte-literal. The four new source/audit files are additive and have exact creation/readback identities. No existing source, audit, controller, native cohort, reference, original receipt, or payload is changed.
