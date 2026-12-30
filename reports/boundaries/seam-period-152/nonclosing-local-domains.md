# N152LocalDomains: necessary domains from actual nonclosing windows

**LEAN-VERIFIED necessary constraints.** For the original rec0/U20/V3 fixture with genuinely independent152 seam phases, actual acceptance in source windows20..34 and 96..110 implies sixteen direct coefficient domains on each lap. Each corresponding lower/upper bound is also proved. These32 constraints apply to the actual seam entries `(Q t).getD i 0`.

Construction of an accepted seam, a decimal Lychrel witness, and a decision of196 remain unresolved. The result supplies justified input restrictions for the fixed N152 construction.

## Exact hypotheses

The strongest endpoint uses original `N152Audit.edge152` acceptance at phases20..34 and 96..110, plus seam width18 at phases20..35 and 96..111. It requires neither edge75 nor edge151. In particular, `Q76` remains independent of `Q0`.

The initially proposed20..32 window was too short for the imported monolithic `OriginalFacts` record. Its last rows use source phases33/34 and the target width at35. The proof preserves that full dependency extent; the second window reaches110/111 accordingly.

`first152_coefficient_domains` and `first152_coefficient_bounds` specialize the window theorem to actual acceptance of all152 original edges and `N152Audit.Width18 Q`. They introduce no independent residue, carry, solver status, or saved numerical-domain premise.

## Direct coefficient interface

The seam indices below are zero-based. Entries are raw pair coefficients in0..18, rather than decimal digits. The same domain holds at the first and second phase shown.

| First phase | Second phase | Seam index | Allowed coefficients | Lower | Upper |
|---|---|---|---|---|---|
| 20 | 96 | 16 | [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] | 0 | 13 |
| 20 | 96 | 17 | [4, 13] | 4 | 13 |
| 21 | 97 | 17 | [0, 2, 5, 7] | 0 | 7 |
| 22 | 98 | 17 | [0, 1, 4, 5, 10, 11, 14, 15] | 0 | 15 |
| 24 | 100 | 16 | [0, 1, 5, 6, 10, 11] | 0 | 11 |
| 24 | 100 | 17 | [4, 13] | 4 | 13 |
| 25 | 101 | 16 | [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17] | 0 | 17 |
| 25 | 101 | 17 | [0, 5] | 0 | 5 |
| 26 | 102 | 17 | [1, 10] | 1 | 10 |
| 27 | 103 | 17 | [0, 5] | 0 | 5 |
| 28 | 104 | 16 | [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16] | 0 | 16 |
| 28 | 104 | 17 | [1, 10] | 1 | 10 |
| 29 | 105 | 17 | [1, 2, 4, 6, 7] | 1 | 7 |
| 30 | 106 | 17 | [3, 4, 8, 9, 13, 14] | 3 | 14 |
| 32 | 108 | 16 | [0, 1, 4, 5, 10, 11, 14, 15] | 0 | 15 |
| 32 | 108 | 17 | [1, 10] | 1 | 10 |

`coefficientDomains` and `coefficientBounds` each contain16 literal rows. `window_coefficient_domains` proves every domain entry by the exact corresponding imported `N76NarrowedWitness.NarrowedDomains` field. `coefficientAt_seam` derives the coordinate identity from the original junction word, its actual left-padding length, and the supplied seam width. The finite bounds-link proof verifies that every permitted coefficient lies inside its displayed interval.

The second-lap phase changes by76 while the seam index stays fixed. For the fixed numerical model, the physical column is `22 + floor(10*t/76) + index`; moving to the second lap shifts that column by10. Historical valuation IDs are retained inside the imported proof interface and are not numerical-model IDs for the second lap. This package supplies direct coefficient statements; it supplies no numerical carry-coordinate identification.

## Proof construction and reuse

`WindowAccepted` localizes the actual edge premise to20..34. `WindowWidth` keeps widths through35. A completion fills unused seam slots with18 zero coefficients, giving older width-only helpers their wider input type. `completed_edge` proves that every used original edge is unchanged, and `completed_fullVal` proves that all used imported valuation coordinates are unchanged. Acceptance of any unused completed edge is neither asserted nor needed.

Seventy-eight necessary physical source-row bridges retain the published row formulas and low-level original normalization laws, with acceptance weakened to the nonclosing window. These are interface extensions of existing bridge proofs. The entire `OriginalFacts` record is reconstructed from those actual rows. The existing `narrowed_domains` and `fixed_carries` algebra is then imported unchanged; its numerical restrictions are credited to the earlier work.

`actual_windows_to_local` converts the first window directly. For the second, it extracts coefficient bounds from each actual accepted source, then applies the published `localEdge_shift76_variable` theorem to the same arbitrary source/target seam lists. This preserves physical carries, moving trims, padding, and original acceptance. Equal seam words across the two laps are never assumed.

## Main endpoints

- `window_original_facts`: original arithmetic facts from the local physical window.
- `window_narrowed_domains` and `window_fixed_carries`: unchanged imported restrictions with local premises.
- `actual_windows_coefficient_domains`: both genuine laps satisfy the16 direct domain rows.
- `actual_windows_coefficient_bounds`: both genuine laps satisfy the16 lower/upper rows.
- `first152_coefficient_domains` and `first152_coefficient_bounds`: interfaces for the actual full N152 target.

## Verification and limits

All five private modules compiled with Lean4.19.0 and independently replayed with pinned official `lean4checker` commit `e11f65c651edd58d68ba260015d2bfde5102cd7f`. All18 printed endpoints were audited; only `propext`, `Classical.choice`, and `Quot.sound` occur. Every stage ran with one CPU,8GiB address space, and 1200-second wall/CPU limits. The largest successful stage used4811836KiB; total successful compilation/replay wall time was239.568 seconds.

Earlier elaboration failures and one interrupted replay remain privately retained. Final sources match their successful receipts. Public relocation changes import paths only. Independent final source and publication-candidate semantic reviews passed.

The unchanged repository gate `python3 tools/verify.py --changed e87197b3cfcd97fd6ab4fc04fa56bc39336c98d0` completed **ALL CHECKS PASSED**: five builds, five fresh official independent kernel replays, and 18 permitted-axiom audits. It used311.355 seconds,301.188 CPU seconds, and 4824432KiB peak child RSS on one CPU with an8GiB address-space limit.

This is a necessary interface for a fixed construction. It does not assert a formal equivalence for the entire numerical model, a feasible assignment, an accepted seam, a witness, or a global exclusion.

## Source map

- `lean/P196/Boundaries/Seam152/LocalDomains/Window.lean`: local predicates, completion, actual bounds, and imported coordinate reuse.
- `lean/P196/Boundaries/Seam152/LocalDomains/LocalRows.lean`: physical row bridges with localized acceptance.
- `lean/P196/Boundaries/Seam152/LocalDomains/Facts.lean`: unchanged original-facts record and imported algebraic conclusions.
- `lean/P196/Boundaries/Seam152/LocalDomains/Coefficients.lean`: direct seam coordinates, literal domains, and certified bounds.
- `lean/P196/Boundaries/Seam152/LocalDomains/Transport.lean`: actual two-window transport and N152 target corollaries.
