# Uniform decimal bulk cycles: exact proof map

Sources: REPORT_204 Theorem 3 and REPORT_214's uniform temporal-cycle classification. The complementary nonuniform two-cell result is already in PaperTwoCell.DecimalCycles.

## Actual transition semantics

This package imports the unchanged `PaperTwoCell.Step` and `Path` relations. A spatially constant coefficient is the row `(x,x)`. Its two lower and two upper bit carries satisfy the full cyclic schoolbook equations; the next row uses the existing overflow-dependent alignment. The lower/upper streams are proved constant by the existing cyclic-carry lemmas. `change_clock` then proves that changing the overflow bit preserves an actual uniform step.

`uniform_step_formula` derives the necessary coefficient formulas directly from those carry equations, and `uniform_step_iff` constructs every listed transition. If x is below nine the next coefficient is 2x; if x is above nine it is 2x-18; at nine the possible outputs are zero, nine and eighteen. In particular, after any nonempty uniform path the final coefficient is even or nine. The neutral self-loop uses opposite lower and upper carry streams, zero and one; it is explicitly constructed by `nine_step` and iterated by `nine_path`. The two neutral exits are separately constructed by `nine_zero` and `nine_eighteen`.

## Complete cycles and arbitrary durations

The complete disjoint list, in forward transition order, is:

| Cycle | Minimal temporal period |
|---|---:|
| 0 | 1 |
| 18 | 1 |
| 6,12 | 2 |
| 2,4,8,16,14,10 | 6 |
| 9 | 1 |

The finite arithmetic certificate `uniform_least_period` concerns the ten uniform rows in the existing two-digit encoding. It is checked by kernel reduction. It proves both return at the displayed period and absence of earlier positive return. `uniform_iterate_mod` derives all-time modular reduction by strong induction, and `uniform_iterate_returns_iff` gives exact period divisibility for every natural duration.

`uniform_iterate_path` realizes the encoded evolution for any finite clock list. Conversely, `change_path_clock` converts any actual uniform path to the established no-overflow code semantics without changing its rows or length. `uniform_bulk_returns_iff` therefore has an actual `Path` on its left side and exact divisibility on its right side; a recurrence equation is not a hypothesis.

`closed_uniform_classification` adds the neutral-nine cycle and proves exhaustiveness for every nonempty closed actual uniform path. `recurrent_uniform_iff` identifies the recurrent coefficients exactly with the displayed list. `uniform_cycles_actual_edges` proves every displayed edge against the original Step relation for either clock bit. Disjointness and cycle lengths are separately checked.

## Limits

These are periodic bulk results. They do not construct a finite ordinary integer with those interior states, impose compatible finite ends, classify arbitrary spatial periods, prove a finite-template constant-piece bound, or prove a decimal Lychrel instance. Arbitrary clock lists are allowed because the bulk transition is independent of alignment; that does not assert that every such list is an ordinary finite integer's clock.

The package has two modules and fourteen registered theorem endpoints, using only Lean's allowed standard axioms. The repository verifier performs builds, independent kernel replay and endpoint axiom checks before publication.
