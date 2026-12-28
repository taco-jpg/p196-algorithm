# Task51: incoming actual [4,13,11,1]

Status: **SOURCE_ONLY_UNCOMPILED**. The complete Lean source has no proof placeholders. Author source/API checks do not establish Lean acceptance. Independent whole-source review 和 strict compile/replay/imported-audit stages remain pending.

## Exact statements

The module is `P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming`. Its three public endpoints have complete explicit imported examples, all four type maps, 和 respectively 6, 7, 和 9 callers:

1. `admissible_thirteen_eighteen_impossible`: an admissible physical source of width at least2 cannot emit leading columns [13,18].
2. `actual196_thirteen_eighteen_impossible`: a canonical actual orbit196 row of width at least4 cannot have leading columns [13,18].
3. `actual196_four_thirteen_eleven_one_incoming`: a canonical actual orbit196 row at clock k, width W≥5, with columns [4,13,11,1] has W≥9, k>0, k−1<k, 和 one SAME canonical predecessor p at clock k−1 和 width W. It retains admissibility, zero final carry, exact nextWidth W, the entire column transport, columns [2,6,15,10], low carries [0,0,0,1,1], 和 high carries [0,0,1,1,0].

These are necessary conditions 和 exclusions. No local row is asserted to occur in orbit196, 和 P196 remains undecided.

## Leading-pair obstruction

For nongrowing input, the first output13 forces input6, low carry0, 和 reflected carry1. The second paired cell has input x≤18, outgoing low/high bits a,b, 和 equations
a=x/10, 1=(x+b)/10, 18+10(a+1)=2x+b.
The explicit a=0 case gives x≤9 和 an impossible emission; a=1 gives 38=2x+b≤37. The x=9 carry wrap is included rather than discarded.

For growing input, the head equation 13+10a=x0+1 with x0≤18 gives x0=12 和 a=0. The next output is at most9+(12+u)%10≤12 for u≤1, contradicting18. The proof uses only necessary physical equations; it does not infer an actual profile from projected data.

The actual lift has to include W=4. Accepted canonical width bounds give 2W≤k+7, hence k>0. A narrowly adapted canonical-predecessor proof supplies the SAME predecessor at k−1, with its actual width L≥3 和 full column join. This supports the physical pair obstruction. The pre-existing W≥5 helper is preserved literally 和 is not applied outside its domain.

## Four-column predecessor

In the nongrowing branch, the exact successive paired cells are:
(0,0,4) → input2/next carries0,0;
(0,0,13) → input6/next carries0,1;
(0,1,11) → input15/next carries1,1;
(1,1,1) → input10/next carries1,0.
The new scalar proofs split the already bounded low carry explicitly.

The growing branch of output [4,13,...] first has input13 和 low carry1. Its second emission forces reflected carry1 和 input18; the alternative input8 is incompatible with the retained high quotient. The SAME actual predecessor would therefore have leading [13,18]. The actual obstruction applies at its guaranteed width L≥4, excluding that branch. Only then does zero overflow identify L=W.

All short-width cases are physical equalities in the SAME function:
- L=4 gives p0=p3, contrary to2 versus10.
- L=5 gives p1=p3, contrary to6 versus10.
- L=6 gives p2=p3, contrary to15 versus10.
- L=7 identifies the retained high carry at L−4 with low carry3, forcing0=1.
- L=8 identifies it with low carry4, again forcing0=1.

The surviving nongrowing family is not excluded. No minimum-width result is mistaken for a global return contradiction.

## Exact Task50 connection

Task50 source/audit1783882c4f77f2ee1e024eca633d090f6945863f 和 genuine2155dc98/finalf6e4f623 supply
`NineSevenThreeFourIncoming.actual196_nine_seven_three_four_incoming`.
It returns the SAME p at original clock k−1, width W≥9, with [4,13,11,1], low[0,0,1,1,0], high[0,1,1,0,1], canonical data 和 full transport.

The new direct endpoint applies with its clock argument equal to that exact k−1, its digits argument equal to that exact p, 和 width W. It gives the following canonical row at literal clock (k−1)−1, width W, with [2,6,15,10]. Task50's witness 和 all joins/carries remain available. This is the exact consumer relationship; the present module imports only accepted Foundation 和 Prefix, not the uncompiled Task50 module. No two-step composition theorem is claimed in this packet.

## Provenance 和 limitations

Twelve utility declarations are literal from Task47's authenticated source8cb8; they receive no new proof credit. The width4 predecessor helper is an explicitly recorded four-frame adaptation. R134 checked only the three bounded algebra implications in consultation; that is not independent whole-module review.

The only similarly named prior search result, phase49_thirteen_eighteen_impossible at5f979850, assumes a phase49 terminalDomain 和 fixes destination indices2/3/4 to16/13/18. It does not supply the leading pair theorem. Current Issue505 和 exact module/theorem queries found no competing Task51 owner.

No scalar census, Lean process, accepted-proof replay, original log/parser/archive acquisition, opaque-object read, ref mutation, or workflow action was performed. All such operation counters remain zero.
