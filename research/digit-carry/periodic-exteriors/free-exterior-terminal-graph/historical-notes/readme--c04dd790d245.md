# Free periodic exterior / exact moving-center graph — 2026-12-31 Pacific

**Exploratory arithmetic result, not Lean-checked. Decimal Lychrel existence remains open in this work.** Original reverse-and-add. No fixed P53 exterior or predetermined bulk.

At folded cut i, temporal state (A,B,H) records incoming low carry, outgoing high carry, and previous high emitted digit on growth clocks. A,B bits, H digit. True outer boundary A=0,B=g,H=1. An edge to (A',B',H') labeled a cyclic temporal column q requires l=q+A-10A', r=q+B'-10B, l,r in 0..9, q(next)=l+(H on G, otherwise r), and H'=r on G. First column positive. BFS enumerates every cyclic q trajectory using both B' choices and exact temporal viability.

**NEW reachable P34/p9 interface:** T12 GFFF*3, exterior 34 columns, nonconstant spatial cycle length 9. ASCII encode q as chr(48+q), phase-zero P=:4667<9@@=02:A70B65B4B>9>8<A:46405, B=5B481?405. Boundary masks (A,B,H)=(3492,674,1349), clock zero LSB; H nibbles in increasing growth-clock order. All 12 prefix and bulk phases separately satisfy RunCoverCertificate.Good. Full spatial return needs 72 clocks, growth 18 digits (9 pairs). All exact rows:
```
0 :4667<9@@=02:A70B65B4B>9>8<A:46405 5B481?405
1 15:<=:37>;4239?79?;>==>55=;;95::45 :>=<97:45
2 2;16817?939479:@9;4:889;;7439<119; 1:859@09;
3 523<@2?:97B8?91>03:0AA933?87943392 40A;9<292
4 :475=6;19@@B:9481702??977:A>B866B4 81?4055B4
5 15;<9:83;6>@:0><98728<5A>89=>A><?= <97:45:>=
6 2;3601A72>9>12959A>4A4<?9B97:@:6<8 59@09;1:8
7 527<03>?590934B;9?9:>:5<0A9@1>1>4A ;9<29240A
8 :4?4179;;B0B69A40<02:1<42?0=4848:? 4055B481?
9 15::58A14;99?@7<4332324768648<<<97 :45:>=<97
10 2;11;A>39300<=@49664648><@<8A5659@ 09;1:859@
11 52333@97B60158=9B<<8<8A96>5B>;<;9< 29240A;9<
```
This solves exterior-to-bulk compatibility for a new body, NOT the true center.

Exact moving-collar criterion: at v, process symmetric local coefficient word R ++ optional true center ++ reverse R from incoming A; require final B. On growth append H to emitted low-first digits before refolding. When odd growth creates one folded pair, consume it into the exterior along a spatial edge only if its label at next phase matches the emitted first pair, then move cut along edge. A cycle in (v,phase,collar) at even widths after odd-growth gives exact return while adding actual folded pairs. With safe fixed prefix and nonpal seed it implies decimal existence by original CompleteStep / RunCoverCertificate.macro_exists. Finite graph cycle criterion is complete for the restricted fixed-calendar, fixed-width collar class; any infinite path eventually remains in a cyclic spatial SCC.

Computations: T12 GFFF graph exhausted (136652 reachable ordinary vertices,137003 edges, SCC sizes 9,1,1,1); T8 GF graph exhausted (244784 vertices,263584 edges, SCC sizes20,20,1104). Every exported edge independently checked against above equations. No pure center cycle. No collar cycle GFFF k<=5 (89,139,564 candidate states at k5,226824 edges); GF k<=4 (596,348,896 states at k4,10602224 edges). T24 GFFF cap 2M states, not exhausted. Longer heuristic collars up to12 found finite continuation only. These are restricted arithmetic computations, not kernel-certified impossibility theorems. No Lean toolchain in this agent. Full source/logs saved in originating chat. Next: P34/p9 actual cap at72 clocks or symbolic inverse-carry SCC synthesis for GF recurrent 1104-vertex component rather than brute dense cap scans.