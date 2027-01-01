# Overlapping periodic cuts and cross-trajectory contact-edge splicing
2027-01-01 UTC. OPEN. Computed synthesis, not Lean verified. No Lychrel seed.
 
Prior checkpoints: [weighted periodic contacts](../periodic-weighted-contacts-20270101/README.md) and [free calendar](../free-calendar-periodic-quotient-20261231/README.md). The repository README still states that existence is open.

Choose disjoint repeated intervals by suffix DP maximizing removable length with alternative tie-break weights. Each start, period <=P and endpoint with >=K whole copies is considered, but only one representation per scoring policy is selected. Search every internal cut of each selected source stock. Its rotated insertion is the same expansion by periodic word equality. Require the overflow-dependent high-side conjugacy, both actual carry loops, emitted folded tile equality and destination period divisibility. Signed variation has a floor: reference extra count minus the largest removable count allowed by both intervals and carry endpoints. If no valid cut exists, the source count is fixed. All source intervals are disjoint. The shifted high cuts preserve mirror alignment in the normalized digits; the actual center is retained.

Each sampled edge has its own reference source a_e and reference target b_e, with x' = b_e + M_e(x-a_e). Edges from distinct ordinary integer trajectories can be spliced at identical literal skeletons (including ordered stock intervals in the compressed word, their periods and true center), even if their reference counts differ. Enforce each edge's own floor/dead equality. In the physical-length circulation, transform a live arc lower bound L by subtracting L from its source supply and adding L to its target supply. Compose with exact feedback and surplus arcs only for lineages surviving every lap. A feasible self-cover and full physical replay would give a finite witness by the earlier induction criterion. No such self-cover has been found.

To discover alternative contact edges, perturb sampled extra counts, re-encode, and retain only variants with the exact same source skeleton. Follow the actual integer dynamics from each new start, then combine certified edges in the graph. These are new candidate seeds, not claims of reachability from an older orbit. Trim zero-in/out vertices to a directed core (not necessarily an SCC). Sample closed walks, not all possible walks. Deduplication includes the affine maps, floors and endpoints. Divisibility and actual expanded replay remain required for any candidate.

## Reproduction

Build overlap_lower.cpp and splice_focus.cpp with g++ -O3 -std=c++17. The checked-out relative include resolves the previous scout.cpp. The local build used the equivalent archived local include. RNG seeds fixed. No exhaustive all-graph closure claimed.

| Command | Physical transitions | Positive controls | Signed controls | Saved lineages | Flow tests |
|---|---:|---:|---:|---:|---:|
| overlap_lower 12 3 3 200 300 0 | 60000 | 3529 | 3417 | 719 | 0 |
| overlap_lower 12 3 0 150 800 1 | 120000 | 7058 | 6144 | 42 | 2336 |
| overlap_lower 160 3 1 20 300 4 | 6000 | 352 | 328 | 0 | 328 |
| overlap_lower 12 3 2 100 300 2 | 30000 | 1764 | 1646 | 1 | 132 |
| total | 216000 | 12703 | 11535 | 762 | 2796 |

No feasible relaxed flow in these tests. No nonzero floor on a live edge was observed; partial deletion is a general extension, not an observed rescue. The rescued lineages are relative to the old fixed cut on the same selected representations.

Focused branch graph logs:
```
$ splice_focus 12 0 30 400 100 0 1000
variants=948 repeat_nodes=100 pool=3443
transitions=103008 nodes=55098 edges=55220 dedup=47788
core=208 branches=16
walks=50 cycles=12764 relaxed=0
walks=100 cycles=22390 relaxed=0
$ splice_focus 12 2 30 400 100 0 400
variants=358 repeat_nodes=0 pool=1630
transitions=46368 nodes=41715 edges=41703 dedup=4665
core=0 branches=0
```

Earlier pilot splicing runs: fixed policy 40,000 transitions, 1920 walks tested; multiple policies 45,000 transitions, 1296 walks; unfocused branching 460 variants, 79,200 transitions, 6727 walks. All failed the relaxed flow. The focused 22,390 counted sequences are not rotation-canonicalized and may overlap with other runs. The archive in the conversation preserves full local sources and logs; the two principal source files are reconstructed in this folder with repository-relative include and shortened comments. Independent Python integer replay checked 5605 signed perturbed transitions with original n+reverse(n), true center and nonpalindromicity.

No Lean 4.19.0 executable available locally. Serotine status authenticated but did not expose available-slot count; previous registration was rejected, no new registration attempted. No agents stopped. No proof claimed.
 
Next constructive direction: solve a joint bounded path-and-inventory integer model on the observed branching core rather than sample further random closed walks. A satisfying walk still needs a physically verified live surplus and all-time induction.
