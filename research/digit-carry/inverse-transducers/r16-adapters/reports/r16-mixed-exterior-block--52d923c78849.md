# R16 mixed-temporal exterior: separated stationary head and moving seam

2027-01-01 UTC. **OPEN. Computed finite graph, not Lean checked; no decimal Lychrel seed asserted.** Reviewed main 7c556c294f0aec3ddd56b1e41e89cf8c6d1344b0, free-calendar-periodic-quotient-20261231, and R16 growing mirror body glue a9a9a2814985e1a5b1f79c048b35b856c2795d4d. The existing P53 direct mixed-block SMT and weighted-prefix exclusion mean that rerunning the same P53 cap model is not a distinct constructive route. Instead target the separately verified true-center R16 mirror body, with independent outer and inner temporal blocks.

## Exact physical sufficient construction

Let T be a multiple of 16, with GFFF repeated. At a stationary outer cut the original low/high state is (l,h,z); z is the previous high emission at G, unused at F. Choose q in 0..18 and v in {0,1}; set (u,A)=divmod(q+l,10), B=q+v-10*h, requiring 0<=B<=9. Emit A+B at F or A+z at G, and pass (u,v,B) (ignore delay at F). At the actual outermost cut l=0, h=g, z=1 on growth; q>0 at every phase. The first coefficient condition ensures canonical realization, and the leading overflow is the actual one. These are the original folded column constraints. A spatial edge is a full cyclic temporal path of the coefficient q, using all actual binary choices.

A homogeneous stock is a vector with h=1-l and z=9*l at G; q=9 then gives an exact 9-emitting self-loop in all phases. It can be inserted arbitrarily many times. Let a stationary outer head path reach this stock profile. Independently seek a finite collar in a moving frame with shift s=1 exactly at R16 phases 4 and 12 modulo 16, zero otherwise. For s=1 use z=A_right, requiring A=z at the source cut and choosing the next pending w in 0..9; emit B+w and pass (u,v,w). The corresponding stock port has z=9*(1-l). In a growing row this shift is the literal one-cell reindexing, not an artificial shift of the decimal center. At the first collar column it makes the extra emitted stock cell exactly 9. At the inner cut, for s=1 use the R16 frame's actual first body low emission as pending z; its original G compensation accepts the actual last collar high emission. For s=0 use the original R16 frame states directly. Accept only genuine R16 frame inputs at every phase, including the actual end of its true-center cap. The prior kernel-verified body theorem is conditional on that matching head walk; it does not supply it.

If the two paths exist, the stationary outer head is fixed in each temporal phase, the 9 stock grows by one at each s=1, the collar returns in the moving frame, and the R16 body has nondepleting stock. The full row therefore has an exact T-step return with the independent outer stock increased by T/8. All phases are safe by the R16 body's high coefficient different from 11, so induction gives a finite positive decimal Lychrel seed from the first ordinary image. This is a sufficient paper construction conditional on a matching outer/collar pair, not a verified instance. No collar assembly or true-center replay was claimed in this run because no new compatible exterior was obtained.

## Executed exterior graph

The search enumerates all temporal paths, pruning only unreachable end coefficients by a 19-bit backward mask. For exact mode every edge closes its temporal coefficient ring. For block mode at a given common spatial depth, each 16-phase block may have a different current cut state. Take the union of their open start/end coefficient relations, and retain only edges with endpoints in the same SCC (an edge on a temporal cyclic walk). Enumerate all permitted open successors. Induction proves that every block of any finite temporal multiple lies in this layer set, although correlations between consecutive blocks are lost. A completed empty layer would therefore exclude that architecture for all multiples; a truncated layer is not an exclusion. In particular the second column already admits non-diagonal temporal block edges, so the direct T16 exhaustion cannot be extrapolated to mixed blocks.

Exact mode counts (arcs includes the artificial root insertion):

| T | discovered | expanded | arcs | stocks | capped | max discovered tree depth |
|--:|--:|--:|--:|--:|--:|--:|
|8|366|366|366|0|0|12|
|12|100550|100018|100790|1|0|66|
|16|13170|13170|13170|0|0|12|
|20|44160|44160|44160|0|0|5|
|24|300000|249815|300001|0|1|14|
|28|300000|264013|300001|0|1|4|
|32|1000000|863290|1000001|0|1|4|

For the complete T8,16,20 traversals each real arc adds a new state (arcs including root = states); no edge revisits a state. Thus the exact graphs are acyclic, with maximum spatial path lengths 12,12,5 respectively. This excludes a stationary periodic exterior of arbitrary width at these exact temporal periods, and consequently a growing stock attached to such an exterior, not arbitrary varying-head R16 adapters. T12 recovered the already known P53 head as positive control (phase-zero word in reverse order):
9 9 12 13 0 14 9 7 5 15 6 6 16 8 2 0 8 17 10 12 1 7 5 6 10 5 9 16 14 9 14 18 4 18 5 6 18 0 7 17 10 2 0 13 16 16 9 12 7 6 6 4 10.
This is an exterior, not a finite seed; the existing P53 center obstruction still applies.

Mixed T16-block layer results:

| depth | input states | cyclic relation edges | non-diagonal | successor states | stock states | capped |
|--:|--:|--:|--:|--:|--:|--:|
|0|1|1|0|16|0|0|
|1|16|16|12|1024|0|0|
|2|1024|100|90|27488|0|0|
|3|27488|361|342|369434|0|0|
|4|369434|361|342|2000000|0|1|

The first mixed-layer relation forces boundary coefficient 10, but the next layer has 12 off-diagonal cyclic edges. The abstraction becomes too loose by depth 3. The next distinct search should retain correlations between neighboring temporal-block ports (e.g. a two-block de Bruijn relation or exact symbolic joining of synchronized columns), instead of increasing the uncorrelated state cap. A separate Python enumerator independently reproduced all T16 depth counts 1,16,256,1392,3600,1497,208,480,2224,2032,1000,456,8,0; it reached the empty layer, but was interrupted before its final hash print. No Lean kernel run performed.

## Reproduce

C++17, no solver. The published head.cpp blob 9706a06464298cb4544be18f68cf5ed5fba93127 matches the executed local file; SHA256 8094dee1c7dab76c944990a5e3363dd0607b1eb9ad9aee046316a0187546fded. Although the file header names 16 and 32, exact mode also supports the tested periods 8,12,20,24,28 (all fit the 128-bit packing).

```sh
for t in 8 12 16 20 24 28; do
  g++ -O3 -std=c++17 -DCLOCK=$t head.cpp -o head$t
  ./head$t exact 300000
done
g++ -O3 -std=c++17 -DCLOCK=32 head.cpp -o head32
./head32 exact 1000000
./head16 block 2000000
```

Serotine status authenticated but did not disclose free slots; no agent registered, stopped, or displaced. No proof of existence obtained, and the capped searches remain undecided.
