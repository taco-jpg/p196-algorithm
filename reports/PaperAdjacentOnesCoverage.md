# Source coverage for PaperAdjacentOnes

This package proves the exact all-parameter spatial exclusion for the time-rooted decimal family `(11 0^r)^k`, with `r>=1` and `k>=1`. The public endpoint is `P196.PaperAdjacentOnes.no_reachable_spatial_cycle`. The stronger prefix bound is `source_spatial_depth`.

| Source | Confirmed formal coverage | Claims kept separate |
| --- | --- | --- |
| `reports/Agent12AdjacentOnesFamilyNoGo.md` §§1–3 | The literal root equations; every closed root forces `r=3`; all positive `r,k` have no six-column prefix and no reachable spatial cycle. | The exact `2^k` root-history count, zero count for other positive r, full one-block carry choice and both source-model directions are completed by PaperAdjacentCounts. |
| `reports/Agent12ThreeColumnAllK.md` | Every actual time-closed prefix of width at least three has the three printed coefficient blocks, and the next inputs have the printed two free carry-bit form at every five-time block. | The converse/gluing, exact `4^k` complete carry-history count, and constructive source-model round trips are completed by PaperAdjacentCounts. |
| `reports/Agent12FourthColumnAllK.md` | The literal fourth input and complete local fourth transfer are used as prerequisites. | The eight-state SCC classification, weighted matrix, characteristic polynomial, and all-k history counts. |
| `reports/Agent12FifthColumnAllK.md` | Complete local fourth/fifth realizations are enumerated from exact steps; a checked rank certificate forces every closed temporal walk into the source's three-state set. | Exact graph census, weighted matrix, trace formula, and odd/even history counts. |
| `reports/Agent12SixthColumnNoGoAllK.md` §§1–4 | Full unbounded-k six-column impossibility and the root-to-reachable-cycle consequence. The finite transfer is complete, and its compatible source/target fourth coordinates are proved disjoint. | Computed census totals (25 states, 54 pairs, 104 paths, and source/target cardinalities), independent finite-k controls, and unrelated base controls. |

## Semantic interfaces

`Step` is proved to extract from the existing `MultiCounterJunction.TStep`, and every such arithmetic step has a true transducer lift with the correctly updated mismatch flag. `mem_paths` proves both directions between the finite enumerator and the step-by-step `Realizes` relation. A trace records its initial/final coefficients, every intermediate coefficient, every guessed high carry, and every outgoing carry/digit port.

`Prefix` contains arbitrary genuine `TStep` columns, each closed after the original `5k` time steps. `block_witness` extracts each complete five-time slice. The first-three-column patterns are derived from these slices and temporal closure; they are not premises of the sixth-column theorem. The complete fourth/fifth relation is the `fifthPaths` enumeration, whose semantic iff is `mem_fifthPaths_iff`. The rank candidate is trusted only after all 76 source/label slices have been checked by kernel reduction. A generic closed-walk rank lemma then supplies the all-k conclusion.

`SourceStep` matches the paper's digit quotient: it requires the outgoing upper partner digit only at overflow times. `SourcePrefix.toPorts` fills the unused nonoverflow digit fields using the previous upper digit. `PortPrefix.toActual` then reconstructs the mismatch flags. Both constructions preserve every coefficient and chosen carry, so the public source-graph theorem does not merely exclude cycles in a stricter flagged or digit-refined graph.

`PositionEdge` uses complete original-time source histories, with coefficient bounds and temporal closure. Its state is the finite temporal vector of carry/digit ports. `ReachableCycle` means a finite path from the canonical root followed by a positive directed closed walk. Generic walk concatenation, repetition, and truncation produce a six-column prefix from any such reachable cycle.

The graph permits zero as the first coefficient, a harmless strengthening for this exclusion: the first two ones and the following zero already force the canonical first coefficient to be nine. No center acceptance, palindrome avoidance, ordinary integer orbit, or Lychrel conclusion is inferred.
