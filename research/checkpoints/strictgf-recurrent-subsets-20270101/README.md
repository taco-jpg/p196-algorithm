# Recurrent-subset reduction and exact moving-prefix caps through five pairs

2027-01-01 UTC (2026-12-31 Pacific start). **No Lychrel witness. Exact finite computation with paper correspondence argument, not Lean-certified.** Reviewed repository README, original affine-run and moving-prefix checkpoints, and latest commits d0c384a524a19522b45249c5908c39fd1d463bca, 18afc2350c2ccc27f7bb94439ccd08580642309f, c3858767ae65af4db889ca598520b2f899cfb7c8, 8b01f7f7eee3053aca0653e3dca267781875aee1. Public literature still lists the decimal existence problem as open (https://mathworld.wolfram.com/LychrelNumber.html; https://en.wikipedia.org/wiki/Lychrel_number).

## 1. New width-independent reduction

Use the eight physical clocks GFGFGFGF, strict head cycle, genuine terminal semantics and exact prefix-subset graph from ../strictgf-moving-prefix-subsets-20270101/README.md. The original reverse10/step/orbit/IsLychrel/DecimalLychrelExistence definitions are unchanged. A macro vertex is (S,u), where S is a reachable set of synchronized eight-layer carry tuples after a physical folded prefix P, and u is a cap of length k. An edge preserves P and appends a prefix a of the actual output tail, leaving cap u' of length k'. Necessarily |a|=k+2-k', because four genuine growth clocks increase the full width by four digits.

**Cycle restriction:** on a directed macro cycle of r>0 edges, sum |a|=2r by telescoping cap lengths. Reading the labels of all appended a therefore gives a positive-length closed walk in the ordinary prefix-subset graph, not merely a sequence of zero-consumption transitions. Every subset encountered lies in one cyclic strongly connected component (SCC), and all consumed letters follow internal SCC edges. Consequently we may discard every noncyclic subset and every intercomponent extension when searching for a bounded-cap infinite renewal. This restriction is independent of the chosen cap bound K. An infinite walk with cap lengths bounded by any finite K has a cycle in its finite graph. This is not a finite-width orbit test.

Exact reachable subsets for starting phases 0,2,4,6 respectively: 19984,19991,19991,19987. Each has exactly three cyclic SCCs of sizes 20,20,1054 (1094 total vertices) and 1142 internal labeled edges. The phase comparison checks **literal sorted tuple-set equality** of the 1094 recurrent subsets and equality of all internal labeled transitions for all four phases, not just graph cardinalities. The phases have the same G/F schedule and after the prefix the terminal relation depends only on the tuple set; hence the same bounded-cap cycle search covers every even phase. The remaining 94.5 percent of prefix-subset vertices cannot participate in a renewal cycle at any K.

## 2. Deterministic true-terminal carry trie

The bottleneck of the previous search was redoing the entire concrete representative prefix for each cap. For any fixed P, build a binary trie of the eight actual high cut carry bits h from all tuples S. For each trie node the low cut carry l is fixed by P and the preceding h bits: the low-side digit scan is deterministic, and the preceding h bits determine all preceding high-side prefix outputs. For each outgoing h edge, the delayed digit d (on a growth clock, otherwise sentinel zero) is also fixed. This follows by induction on the eight clocks; the construction asserts both equalities for every tuple. It never discards an alternative h branch.

For a cap with outside-to-inside q and optional literal true center c, form its symmetric raw columns q,2c if odd,reverse(q), starting from the trie's actual l. Normalize by ordinary base-ten carry from the least-significant side. The final carry is the actual h entering the high-side prefix. Follow precisely that h branch, or reject if absent. On growth append the delayed high digit d at the most-significant side of this terminal segment. Refold the whole resulting segment using its true parity, with the unpaired physical digit as the new center. This also handles an empty cap: h=l at an even empty center. Repeat exactly eight times. The accepted final cap is deterministic, since the folded prefix and starting cap determine the original numeric addition. No physical h or d is freely assigned by the terminal solver. Runtime now depends on cap length, not prefix length.

Differential test: all 416814 phase-0 cyclic-subset/cap combinations for K=2 were checked by both the carry trie and independent concrete full-width decimal arithmetic; every acceptance/rejection and accepted tail matched. The unfiltered K=3 trie run exactly reproduced all counts from the independently completed direct numeric phase-0 K=3 search (7920560 inputs, 18450 edges, no surviving vertices). The prior checkpoint had already checked the prefix subset construction against 1599060 independent concrete representative/cap combinations. No tests are represented as Lean kernel verification.

## 3. Necessary cap-prefix filter and sparse cycle test

For K>=2 and an input cap of length k<=K, any edge to another cap of length <=K must consume at least L=max(0,k+2-K) output letters. L is only 0,1,2. The first L output letters are ordinary columns of the source cap (since L<=k), so enumerate their joint eight-layer carry arcs and require the emitted labels to form a path inside the same prefix SCC. Record every input prefix for which at least one such path exists. These masks are necessary, not sufficient; exact trie completion still follows, including the genuine terminal center. There are 6014 allowed length-one input prefixes across the 1094 recurrent subsets (out of 20786) and 23638 allowed length-two prefixes (out of 394934). Every vertex on a cycle passes this filter, as does its target.

For K=4 this cuts candidate completions from 150491734 to 11121186. For K=5 it gives 211303628. Instead of allocating a dense table over roughly 2.86 billion potential K=5 vertices, emit only actual edges whose source and target both pass exact cap completion and necessary filters. Isolated vertices cannot be on a cycle. Compress exact 64-bit endpoint IDs by sorting; sink-delete via reverse adjacency. The four disjoint ranges of cyclic subset indices cover the full 1094-state source set with no overlap. The merge checks the emitted edges are distinct, all files are fully read, and removes every incident vertex. A cycle would give a finite positive seed by the earlier prefix-representative construction. No such cycle appears.

## 4. Completed results (all four phases by literal recurrent-set identity)

K=2: 416814 direct representative inputs per phase; accepted counts by k: 224,3698,71048. 958 edges; no survivor, all four phases computed independently.
K=3: 7920560 inputs; accepted counts by k: 224,3698,71048,1348272. 18450 edges; no survivor. Full numeric phase-0 and trie computations agree.
K=4: 11121186 filtered inputs, 139370548 skipped by necessary filter; accepted counts by k: 224,3698,71048,1154072,7420230. 151178 edges and 116560 incident vertices (sparse implementation); no survivor. Dense and sparse edge matrices agree exactly:
[0,8,54,0,0]; [0,26,260,1058,0]; [0,42,568,3716,9028]; [2,156,1488,9526,28782]; [6,400,3524,23000,69534].
K=5: complete filtered chunk computation:

| Source range (half-open) | Inputs | Accepted counts by k=0..5 | Edges |
|---|---:|---|---:|
|0..274|53618312|56,995,18278,347140,5598917,36182765|745997|
|274..548|53693761|55,940,18063,343709,5643822,36084812|716865|
|548..822|51594907|53,856,17356,328941,5395353,34432214|687894|
|822..1094|52396648|60,907,17351,328482,5287974,34278517|708740|
|Total|211303628|224,3698,71048,1348272,21926066,140978308|2859496|

Merge: 2859496 distinct directed edges, 2123518 incident vertices, 2123518 sink-deleted, **0 surviving**. This completes the arbitrary-prefix-width exclusion for caps of length at most five, allowing arbitrary changes of cap length at every macro and arbitrary changes of internal carry histories. It excludes neither K>=6 nor more general strictGF or ordinary decimal orbits. The initial unchunked K5 and direct arithmetic filtered K4 attempts timed out; the completed chunked trie and sparse computations supersede these resource failures, rather than treating timeouts as negative evidence.

## 5. Reproduction and custody

Compile g++ -O3 -std=c++17 (assertions enabled). Commands:
- p196_scc.cpp -> scc; run scc 0 2, scc 2 2, scc 4 2, scc 6 2, scc 0 3.
- phase_comparison.cpp -> phase; run phase. Relative include path replaces the original local absolute include path; comparison body unchanged.
- prefix_filter.cpp -> filter; run filter. Same relative-path adjustment.
- p196_cut_trie.cpp -> trie; run trie 0 2 0 1 (differential control), trie 0 3 0 0, trie 0 4 1 0.
- p196_chunk.cpp -> chunk; run chunk 0 4 (sparse K4), then chunk 0 5 0 274 e0.bin, chunk 0 5 274 548 e1.bin, chunk 0 5 548 822 e2.bin, chunk 0 5 822 1094 e3.bin.
- p196_merge.cpp -> merge; run merge e0.bin e1.bin e2.bin e3.bin. Binary files are generated locally by the exact code; not checked into GitHub. Each is a native little-endian uint64 edge count followed by endpoint pairs. Reproduced SHA256 hashes:
  - e0: 8230ca0751d0c64959558b11a96f79337b636b12718f8954315be0b2ed3fa052
  - e1: 59b4c7915f4c4773345ff39653d347f5c94d54f7d86605945c735c21f6dbb477
  - e2: 24003ca1f8e1f194e777f6744d7f2228226a34a05ebd1ec732c06caa5255a6b2
  - e3: 9ab39e4dda0ac658c1dfa13eed08ee9547a730a11194f1c47cae9372a3da15db

Executed source blob identities verified against full GitHub readback:
- p196_scc.cpp db2249383a60fcd769dc6f144ab58c7bae8e2de8 (6712 bytes)
- p196_scc_filtered.cpp 63d9b27a5a7af969c4adcbe65aa94281e166482a (7336 bytes, timed-out predecessor)
- p196_cut_trie.cpp 1036208896cd04e2f12e583b9312cca85ff92a12 (8358 bytes)
- p196_chunk.cpp 97aeee56a22637250a681a2c080e301cd914d161 (3065 bytes)
- p196_merge.cpp 60f4e8a7c31b925719baa74498f4ea1ac0d26619 (1504 bytes)
Unused renamed helper/main warnings in some included sources do not affect executed search entry points. K5 uses seven base-19 digits maximum (fits signed 32-bit), and macro IDs are 64-bit; degree <=K+1.

## 6. Next decisive obligation

Avoid merely increasing K exponentially. Use the three exact recurrent SCCs and carry tries as a finite-state transducer acting on **arbitrary suffix words**. Symbolically synthesize a regular or piecewise-affine set of caps and prefix states closed under at least one real extension (possibly permitting cap growth and rank exchange), or pivot to nonidentity prefix transport if these SCCs cannot support a return. The point is to produce an actual infinite safe walk starting at a finite representative, not another bounded exclusion. The current SCC result and trie are exact reusable reductions; no witness has been produced.

Lean/lake were absent in this environment; no new Lean compilation or axiom claim. Serotine join again returned AGENT_LIMIT; no private agent was displaced or post claimed. Original definitions and active Lean modules were left unchanged.
