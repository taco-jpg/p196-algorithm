# Repeated 101100 canonical roots: exact source coverage

## Completed source statements

| Source | Formal endpoint | Exact scope |
|---|---|---|
| [`Agent16F2Repeated101100`](../../nondecimal/rooted-exterior-schedules/repeated-overflow-101100-root-histories.md), all-base classification for every positive repetition and every cyclic rotation | `exact_rotated_history_count`, `rotated_history_exists_iff` | Complete duplicate-free enumeration has length `4^k` for bases 4, 5 and 6, and zero for every other base at least two. |
| Same source, every coefficient itinerary is six-periodic | `rotated_history_coefficients`, `canonical_column_coefficients`, `canonical_six_periodic` | The literal printed coefficient block, shifted by the requested phase, is derived from the actual source column; the six-periodic identity includes wraparound modulo `6*k`. |
| Same source, independent carry multiplicity | `block_loop_iff`, `repeated_loop_encoding`, `rotate_history_inverse` | Exactly the carries at positions 0 and 3 are independently free in every block; their complete finite word is retained, and temporal rotation is bijective on the entire history. |
| [`Agent16F2Base4RootClassification`](../../nondecimal/rooted-exterior-schedules/overflow-101100-root-classification.md), all bases and all six phases | `primitive_root_count`, specialization of `canonical_column_exists_iff` at `k=1` | Exactly four full carry assignments in each of bases 4, 5 and 6, and none in all other bases at least two. |

The source's initial coefficient formula `b-1+floor((b-1)/2)` is proved equal to the formal `entry b = floor((3*b-3)/2)`. The finite root word is `G=[true,false,true,true,false,false]`, and `schedule k` is its literal `k`-fold concatenation. `rotatedSchedule_native` identifies the formal rotated schedule with Lean's ordinary `List.rotateLeft` by an arbitrary natural phase, so all `6*k` temporal cuts are covered, not just a preselected subset of phases.

## Derivation from genuine carries

`CarryStep` requires bounded source and target pair coefficients and an actual `MultiCounterJunction.TStep` from `PaperRootRun.rootState`, whose outgoing high carry is the recorded Boolean bit. `carry_step_iff` proves the exact arithmetic characterization from that existing transducer. The first coefficient is positive, as in the source engine. No scalar recurrence, forced entrance, admissible-base list, or coefficient period is assumed in the counted predicate.

The arbitrary-base argument reuses the existing two-overflows-then-zero reset. In every legal six-step block it derives the forced middle coefficients `b-1,b,1`, the initial overflow-then-zero relation, and the actual zero-overflow recurrence with the recorded bit. These give a unique entrance and an exit between 4 and 7 even when the block does not close. A closed history of any positive number of blocks must satisfy both facts; this derives `b=4,5,6` without a finite search over bases and without assuming closure after six steps.

Only after that unbounded reduction is the complete six-bit local certificate checked for the three allowed bases. `block_loop_iff` proves both necessity and sufficiency of the source's carry table. `Run` retains the initial coefficient and every high-carry bit; its coefficient itinerary is deterministic, and the local predicate still refers to the original transducer. Exact splitting of a run and converse concatenation yield the complete independent `2k`-bit encoding. Its decoder proves injectivity for the full carry words, not just for coefficient loops after forgetting carry multiplicity.

The rotation theorem cuts an actual closed history, moves its suffix before its prefix, and uses the computed coefficient at that cut as its new entrance. Positivity propagates through every valid root transition in every base at least two. The complementary cut recovers the original initial coefficient and carry list exactly. Therefore the count for every phase follows from a genuine bijection, rather than a separately assumed rotation symmetry or finite phase check.

## Original source completeness and realization

`canonical_column_counted` takes only an original positive `PaperRootRun.CanonicalRootColumn` for the requested base, length and schedule. It produces a counted finite history and proves equality with every original coefficient through the closing endpoint. `counted_canonical_column` conversely constructs that original column relation from every enumerated history and retains the actual high carry at every time.

The stronger `carry_path_counted` takes a prescribed finite carry list, original coefficient function, temporal closure, first-coefficient positivity and pointwise actual `CarryStep` data. It proves that the exact pair `(initial coefficient, carry list)` occurs in the enumeration and recovers every original coefficient. Thus the count does not identify two different carry choices that happen to have the same coefficient word. Function values beyond the observed finite interval, unused nonoverflow partner digits, and derived mismatch flags are not counted as additional histories. No quotient by temporal rotation or primitive period is taken.

## Overlap and remaining obligations

The two source mathematical root claims above are complete. The `r=1` instance of [`Agent16F2ParametricRootFamily`](../../nondecimal/rooted-exterior-schedules/power-of-two-overflow-root-family.md) is covered through the same word, but the arbitrary-`r` interval classification and its four-history proof are separate. [`Agent16F2RepeatedSecondNoGo`](../../nondecimal/rooted-exterior-schedules/repeated-overflow-101100-spatial-cycle-classification.md) can reuse the complete root table and all-repetition gluing, but its second-spatial-column obstruction and base-four reachable cycle are not asserted here. Likewise, the full reachable-graph statistics in [`Agent16F2FixedBase4AllBase`](../../nondecimal/rooted-exterior-schedules/overflow-101100-reachable-scc-classification.md), its numerical controls, the parametric two-column construction and the diagonal interior-dead claims remain separate source statements.

This package proves first-spatial-column histories and their exact carries. It does not assert a complete exterior, a compatible center, an ordinary integer trajectory, a decimal Lychrel number, or a conclusion about 196.

## Validation

All six modules build with Lean 4.19.0 using the repository's existing imports. Every new module is independently replayed by `lean4checker`; the registered endpoints use only the permitted kernel axioms. No unchecked evaluator, custom axiom, admitted proof, or finite repetition cutoff is used.
