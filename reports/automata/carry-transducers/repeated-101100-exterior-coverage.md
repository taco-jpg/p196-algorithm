# Repeated 101100 exteriors: exact source coverage

## Completed mathematical statements

| Source | Lean endpoint | Complete scope |
|---|---|---|
| [`Agent16F2RepeatedSecondNoGo`](../../nondecimal/rooted-exterior-schedules/repeated-overflow-101100-spatial-cycle-classification.md), all bases, all positive temporal multipliers and all cyclic rotations | `repeated_position_cycle_iff` | The canonical-root source graph reaches a positive spatial closed walk exactly in base four. |
| Same source, arbitrary-k exclusion of bases five and six by the actual second column | `no_two_columns_five_six`, `two_columns_base_four` | Every actual source prefix with at least two spatial columns forces base four, without assuming any primitive temporal period for the second coefficient or carries. |
| Same source, repeated and rotated base-four root-to-loop witness | `base_four_reaching_loop`, `base_four_reachable_cycle` | Nine actual spatial edges reach a literal self-loop for every positive multiplier and arbitrary phase. |
| [`Agent16F2FixedBase4AllBase`](../../nondecimal/rooted-exterior-schedules/overflow-101100-reachable-scc-classification.md), its mathematical unbounded-base cycle classification | `primitive_position_cycle_iff` | The `k=1` specialization covers all bases and every rotation of the primitive six-time word. |
| Original source and existing exact transducer interpretations | `source_prefix_lift`, `actual_prefix_project`, `source_prefix_exists_iff`, `actual_prefix_exists_iff` | Both directions preserve the coefficient functions and actual high carries; prefixes of any width at least two exist exactly in base four. |

`ReachableCycle` is the already proved generic relation: a finite path from the canonical root to a positive closed walk. This is the usual criterion for reaching a cyclic strongly connected component; no computed SCC decomposition or simplicity assumption is supplied as a premise. The existing `Walk` append, repetition and prefix theorems are imported and reused.

## Literal source graph and physical transducer

The source state at each time contains low and high carry bits and the overflow partner digit. `validPort` requires the actual bit and digit ranges. The graph stores zero in the unused partner-digit slot at nonoverflow times, exactly representing the source engine's omission of those fields. `SourceStep` is the displayed arithmetic relation from `bauto3.cpp` and the two Agent16 reports. `PositionColumn` contains the full bounded temporal coefficient and carry history and its closing equation. Its `positive_root` field requires a strictly positive first coefficient whenever the input cut equals the canonical root, matching the engine's special root restriction even on a hypothetical later visit to that same state.

The all-time clock is the literal six-entry word indexed by `(phase+t)%6`. `clock_schedule` proves equality on the original finite interval with the frozen repeated-root package's actual rotated list, which is separately identified with ordinary `List.rotateLeft`. Thus an arbitrary natural `phase` covers every time rotation of every repeated word.

`source_step_of_tstep` derives the source step from an existing `MultiCounterJunction.TStep`; the Boolean carry equals the given outgoing state's high carry. `ActualPrefix.toSource` uses exactly those recorded high carries. In the other direction, `SourcePrefix.toActual` fills each omitted nonoverflow partner digit with the preceding spatial column's actual emitted upper digit and constructs the mismatch flags recursively. Both bridges preserve every coefficient and high carry. Their public theorems quantify over arbitrary prefixes, not only the stored base-four witness.

## Complete second-column obstruction

The frozen `PaperRepeated101100` package derives the first-column base restriction and shifted coefficient table from arbitrary actual root histories. This package does not assume those source conclusions in its public no-go hypotheses. `SourcePrefix.root_parameters` obtains them from the original prefix and extends the coefficient table through the closing endpoint.

At every temporal position, `SourcePrefix.pair_step` derives the second column's actual input port from the first column's coefficient and chosen carry. `PairStep` retains the genuine root carry test as well as the actual second-column step. `PairTrace` records its initial and final coefficient, every intermediate second-column coefficient, every root carry, and every second-column carry. `mem_paths` proves iff membership in the complete recursive enumeration. Both Boolean carry choices are explored at each time, and a branch is discarded only by the proved exact local arithmetic check.

For bases five and six, `rank5_certificate` and `rank6_certificate` cover every bounded starting coefficient and every one of the six temporal phases. Every listed six-step path strictly lowers the stated rank. The ranks are zero or one; the base-six phase-four transient edges are included rather than silently treating every phase as empty. `SourcePrefix.block_rank` applies these complete certificates to each consecutive six-time block of an arbitrary original history. A natural-valued strict rank cannot return after any positive number of blocks. This proves the unbounded-k second-column obstruction without a search cap, an assumed transfer relation, or a coefficient-period restriction on the second column.

Any reachable positive spatial cycle can be traversed often enough to supply a two-column rooted prefix. That generic pumping implication is reused from `PaperAdjacentOnes.Graph`, so the local obstruction excludes every reachable spatial cycle in all other bases.

## Actual positive witness

`WitnessData` contains eleven cut rows and ten complete coefficient/carry columns: nine edges from the canonical root to the source's constant-three self-loop, followed by that self-loop itself. The final two cut rows coincide. Every local carry equation, every coefficient bound, every valid port, the canonical entrance, first-column positivity and the final cut equality are independently kernel-checked over the finite literal data.

`Witness` substitutes `(phase+t)%6` into those data for temporal length `6*k`. Closure follows from divisibility by six. All phases occur for every positive `k`; a checked low-carry-one position proves that every noninitial witness state differs from the canonical root at every rotation. Consequently the positivity restriction is respected exactly, including witness columns whose other phase coefficients contain zero. The nine-edge path and self-loop are then constructed in the actual graph relation. No graph-size census is needed for this direction.

## Explicit limits and overlap

The full mathematical reachable-cycle iff statements of the two sources are covered. The first-column classification and exact root-history counts are imported from the frozen `PaperRepeated101100` package, not reproved. Full transient/reachable-graph totals, the table of all SCC counts, the claim that nine is the minimum reaching depth, the exact weighted-edge count tables in every phase, and the unrelated base-nine/base-thirteen computational controls are not claimed here. The finite transfer and witness data are used only through their proved complete obstruction or genuine-edge properties.

The graph is an exterior position graph. A rooted spatial cycle or arbitrary-width exact prefix does not by itself provide a compatible finite center or an ordinary integer orbit. No claim about a decimal Lychrel number, unrestricted overflow words, the arbitrary-run-length Agent16 parametric family, or the seed 196 follows from this package.

## Validation

All eight new modules build with Lean 4.19.0 and are independently replayed with `lean4checker`. Registered endpoints use only permitted kernel axioms. The finite certificates use ordinary kernel reduction, and the all-base/all-k conclusions use the proved semantic reductions and inductions.
