# Exact adjacent-ones carry-history counts: source coverage

## Complete statements

| Source claim | Lean endpoint | Scope |
|---|---|---|
| `reports/obstructions/overflow-schedules/repeated-adjacent-overflows-exterior-exclusion.md` section 2: all positive run lengths and repetition counts; exactly `2^k` closed root histories for `r=3`, zero otherwise | `P196.PaperAdjacentCounts.exact_family_root_count` | Every `r>=1`, `k>=1`, at the specified time root of `(11 0^r)^k` |
| Same source: a closed root history exists exactly when `r=3` | `P196.PaperAdjacentCounts.family_root_exists_iff` | Both necessity and construction, with actual bounded carry transitions |
| `reports/obstructions/overflow-schedules/repeated-11000-three-column-rigidity.md`, “All-k deduction”: exactly `4^k` time-closed first-three-spatial-column histories | `P196.PaperAdjacentCounts.exact_three_column_count` | Every `k>=1`, before any fourth-column condition |
| Same source: independent block choices and complete temporal gluing | `root_encoding`, `three_encoding`, `three_split`, `realizes_join`, `realizes_split` | Bidirectional decomposition of every genuine complete history, preserving all carry multiplicities |

The exact-count endpoints provide a finite list, a proof that it has no duplicates, an iff between membership and the actual history predicate, and the stated list length. Thus they establish the cardinality of the full history set without relying on a bounded repetition search or a separately assumed graph recurrence.

## Counted objects and the source bridge

A `Trace` records its initial and final coefficient, the coefficient before every original-time step, every chosen high-carry bit, and the derived outgoing low/high/digit ports. `RootHistory` requires only a positive initial coefficient, a genuine `Realizes` trace for the canonical-root inputs, and temporal closure. `ThreeHistory` requires only the positive first coefficient and three consecutive genuine closed traces. It does not assume the printed coefficient blocks, their boundary values, or a transfer-graph classification.

`columnsPrefix` constructs the actual spatial prefix from arbitrary such traces. The frozen `PaperAdjacentOnes` theorems then derive the boundaries and coefficient rigidity from the existing `MultiCounterJunction.TStep` relation. The present package proves exact list splitting and joining, applies the complete five-time transfer certificates, and derives the full free-bit encodings. The root-only block has carries `(1,u,0,0,1)`. When all three columns close, the first two carry blocks are forced to `(1,0,0,0,1)` and `(1,1,0,0,1)`; the third has exactly `(a,b,0,1,0)` for arbitrary independent bits `a,b` at each block.

`source_prefix_root_counted` and `source_prefix_three_counted` extract counted histories from every original `SourcePrefix`; `source_pack_preserves` states that the finite coefficient and carry lists are unchanged. The frozen `SourcePrefix.toPorts` restores only the partner-digit fields that the source does not inspect at nonoverflow times. Conversely, `source_root_realization` and `source_three_realization` construct original source prefixes for every enumerated history and prove that packing them returns exactly that history. The source-model correspondence is therefore constructive in both directions.

`actual_prefix_root_counted` and `actual_prefix_three_counted` extract the same finite histories from the existing `TStep` prefix model. `actual_carry_preserved` identifies the extracted bit with the outgoing state's actual high carry. `root_pack_roundtrip` and `three_pack_roundtrip` prove that the direct port-prefix construction preserves the complete finite history. `root_carries_determine_history` and `third_carries_determine_history` show that the other recorded fields contribute no hidden multiplicity.

The fixed original time interval, coefficient/carry choices, and relevant derived ports are the counted data. The arbitrary values of total functions outside the observed interval, unused source partner digits at nonoverflow times, and transducer mismatch flags are not separate carry histories. No quotient by rotation or by a shorter primitive temporal period is taken.

## Deliberate boundaries

This package does not assert the source's numerical whole-automaton controls, exact finite edge-census totals, two-column count as a separate endpoint, fourth/fifth-column weighted trace formulas, SCC multiplicities, or necklace counts. The fourth/fifth-column weighted traces, characteristic polynomials and all-k counts are now separately registered in [PaperAdjacentTransferCounts](../../../lean/registry.d/automata/root-languages/adjacent-transfer-counts/AdjacentTransferCounts.json), including `exact_four_count` and `exact_five_count`; this does not certify the excluded whole-graph census totals. The already verified all-spatial-width adjacent-ones exclusion remains in `PaperAdjacentOnes`; its files are unchanged. No theorem here asserts an ordinary integer realization, a decimal Lychrel certificate, or a conclusion about the orbit of 196.

The Lean code imports only the established adjacent-ones development and its existing dependencies. The local replay covers every new module, and registered endpoints are inspected for the repository's permitted axioms.
