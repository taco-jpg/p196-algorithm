# Periodic bulk examples and ordinary width gates

Sources: REPORT_204 Theorems6–8 and the finite controls in REPORT_214 section6. The complete five-module package contains twenty-five registered endpoints. It preserves the distinction between periodic bulk carry data and a finite ordinary integer whose clock and interfaces actually realize that data.

## Actual cyclic tables at every time

`Bridge` extends a finite row to every integer index by Euclidean remainder. Its proofs handle positive and negative indices, cyclic predecessors and cyclic successors. `LocalCheck` contains the literal low/high bit bounds, both schoolbook carry recurrences, and the correctly aligned output equation. `checked_step` lifts a complete finite table into the unchanged `PaperMixedCarries.CyclicStep` relation. In this convention the stored upper carry h_i is the paper's incoming upper carry b_(i-1), which accounts for the cyclic shift between the printed table and the stored high stream.

`Table.Checked` additionally verifies every row length and every temporal edge, including the last-to-first edge. `Table.actual_step` yields a genuine cyclic step at every natural time. The finite primitive-spatial tests exclude every smaller positive shift; the periodic extension supplies the stated period itself. Pairwise distinct temporal rows give `Table.phase_injective` and the exact all-time return criterion `period divides t`.

`Examples` instantiates the three literal tables:

| Source example | Clock | Least spatial period | Least temporal period |
|---|---|---:|---:|
| 204 period3 | 0001 | 3 | 4 |
| 204 period4A | 0101 | 4 | 4 |
| 204 period4B | (00101)^2 | 4 | 10 |

Every displayed carry edge is verified by kernel reduction. `examples_actual_steps`, `examples_exact_returns` and `examples_exact_spatial_period` apply at every natural time, without a finite replay bound. The source's separate adjacent-difference-gcd illustration is not counted as an additional registered endpoint. This is not a classification of every period3/4 cycle.

## Width accounting from the ordinary integer

`actual_width_count` derives width = initial width + overflow count from the actual `iterPairs` transition. Its admissibility hypothesis supplies the real terminal bit carry; an abstract width recurrence is not assumed. `ordinary_width_count` connects that identity to the ordinary numeric orbit through canonical representations.

The literal fixed-interface profile is `B W^k H reverse(W^k) reverse(B)`. `ordinary_template_width_gate` takes equality of the actual initial and final complete canonical pairwords with that template. It proves

`total actual overflows = 2 * W.length * gain`.

`ordinary_whole_cycle_gate` additionally retains an explicit hypothesis that the actual finite integer's clock matches the selected periodic table through the claimed return time. Generic clock-count concatenation derives the all-repetition count. At unit growth, `first_count_compatible` gives exactly24,16,20 additions for the three examples. It establishes count compatibility only; it does not supply interfaces or assert the existence of any such return.

## Exact finite failures

`embedding3_source` and `embedding4A_source` verify that the two printed seeds have exactly the claimed complete source profiles. The ordinary numeric steps, without padded reversal or bulk substitution, then give:

| Embedding | Claimed return time | Actual/target widths | Result | First clock mismatch, numbered from1 |
|---|---:|---:|---|---:|
| Period3 | 24 | 38/38 | Full profiles differ | 32 |
| Period4A | 16 | 45/46 | Full profiles differ | 14 |

Both mismatch theorems verify every preceding clock equality as well as the first disagreement. The first example therefore retains the intended clock through the claimed24-step return and still fails the interface equality.

`periodic_bulk_immediate_palindrome` verifies that21110 is nonpalindromic and has full profile2^5, yet its very next ordinary sum is22222. Bulk periodicity alone cannot supply palindrome avoidance.

## REPORT_214 controls

`three_overflows_sharp` verifies the full9129 segment with widths4,5,6,7,7, no palindrome at times0 through10, and a palindrome at11. The universal three-overflow upper bound is already in PaperLowCenters; this package supplies its sharp witness.

`neutral_alternating_counterexample` gives a genuine overflow CyclicStep from(10,9,0,0) to(1,0,10,0), with all carries. `counterexample_alternating_charge` computes the actual output row's alternating charge as11. Thus omitting the source's no-nine restriction invalidates the claimed alternating-zero extension.

`saturated_alphabet_not_closed` gives both actual overflow steps (2,4,6) -> (8,6,10) -> (9,14,7); the second output leaves the nine-free alphabet. The complete forced-overflow period3/4 census and section6.4's mixed-clock congruence are separate claims.

## Verification and limits

The registered root is `P196.BulkCarryArithmetic.Examples.Controls`. All five modules compile under Lean4.19.0 and use only the allowed standard axioms. Independent semantic review checked carry indexing, actual step semantics, exact periods, the numeric width bridge and finite clock controls. Publication additionally requires the repository verifier's independent kernel replay and registered endpoint axiom audit.

No thousand-step observation is used as a proof. No finite ordinary integer realization of the periodic bulk cycles, uniform moving-interface bound, decimal Lychrel number, or assertion about196 is made.
