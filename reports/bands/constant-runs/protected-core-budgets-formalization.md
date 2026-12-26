# PaperBandBudgets — source and exact scope

## Result

The package converts the mathematical claims in `reports/bands/constant-runs/exact-band-algebra-paper.md`, Theorems1–4 and6–8, into proofs about the existing decimal carry normalizer and ordinary reverse-add operation. Theorem5, including its complete ordinary palindrome consequence, is already proved in `PaperEvenProfiles`; this package imports and reuses that work.

The ten new modules expose 58 registered endpoints. The proofs are not bounded-width checks: widths, run lengths, return times, endpoint displacement bounds and tracked-spacer durations are arbitrary natural numbers. Finite kernel evaluation is used only for the source's explicitly displayed short controls and counterexamples. The source's diagnostic trajectories and finite census counts are outside this package.

## Literal semantics and interval convention

`Band q a b s` means that the actual column function `q` equals `s` on the **half-open** interval `[a,b)`. Thus the source's inclusive interval `[a,b]` is represented by `[a,b+1)`. `MaximalRun` additionally requires a nonempty interval, the actual finite-word bound, and unequal adjacent coefficients whenever those positions exist.

The carry is the existing recursive `OverflowCarryNormalization.carry`, starting with zero at the units end. `nextColumns`, `nextWidth` and `RunAncestry.iterPairs` are the existing actual normalization/refolding operations. `clockAt q L t` is the terminal carry of the actual row at time `t`; `overflows q L m` sums those computed bits. Neither a freely selected clock nor a presumed length recurrence appears in the public conclusions.

`ordinary_iter_columns` compares a supplied canonical representation of `Lychrel196.orbit n m` with the canonical representation produced by the actual normalizer. Canonical uniqueness proves equality of widths and all columns. The final ordinary return theorems therefore quantify literal source and target digits; they do not assume an abstract row transition or a numerical identity that still needs a decimal bridge.

## Source-to-endpoint map

All unqualified endpoint names below belong to `PaperBandBudgets`.

| Source statement | New exact endpoints and reused proofs |
|---|---|
| Explicit realization before Theorem1 | `wordSeed_realization` reuses the existing complete `FoldedDecimal.realizingDigit` construction, with positive leading digit, bounded digits, symmetry and the middle parity condition. `wordSeed_orbit_trace` supplies every actual ordinary row of the constructed integer. |
| Theorem1, first carry and complete constant-run digits | `band_carry`, `band_output`. The first digit has the signed entrance defect and all remaining digits have the steady value, including the singleton case. Existing `PaperRunRewrite.norm_run` supplies the corresponding literal list identity and existing `carry_table` supplies the six cases. |
| Theorem2, both reflection offsets | `reflected_run_no_overflow`, `reflected_run_overflow`, `nine_run_no_overflow`, `nine_run_overflow`. Both entrance defects are retained when they land in the same singleton coefficient. Existing `RunAncestry.next_overflow_zero` and `next_overflow_top` already give both outer coefficients involving the appended digit. |
| Theorem3, reset-only whole word | `reset_whole_no_overflow`, `reset_whole_overflow`, `complementary_interface`. The ghost indicators at both ends, the adjacent-sum overflow formula and width-one cases are included. Existing `PaperRunRewrite.nonneutral_zero_interface`, `zero_interface_four_cases`, `nonneutral_overflow_interface` and `ordinary_run_rewrite` cover the complete interface tables and their literal ordinary semantics. |
| Theorem4, sharp core | `protected_step`, `protected_core`, `protected_core_length`, `iter_width`, `ordinary_protected_core`. The final nonempty-core hypothesis implies every earlier core is nonempty; no additional intermediate survival premise is inserted. |
| Theorem4, decimal cycles and returning labels | `regular_return_classification`, `unordered_pair_restrictions`, `band_return_value`, `unbounded_band_return`, `unbounded_ordered_return_restrictions`; ordinary wrappers `ordinary_ordered_return` and `ordinary_unbounded_ordered_return`. Exact all-time bulk arithmetic from `PaperBulkArithmetic` is reused. |
| Theorem4, even-base corollary | `even_base_phase`, `even_base_exact_period`, `even_base_fixed_endpoints`. The period is the exact order of two modulo `(b-1)/gcd(r,b-1)`, including divisibility of every return time and minimality among positive returns. |
| Theorem5 | Already verified: `PaperEvenProfiles.even_successor_iff_small`, `consecutive_even_palindrome`, `consecutive_even_profiles` and the all-even trajectory obstruction. No duplicate proof is counted here. |
| Theorem6, paired nine-carry law and four flank cases | `nine_run_no_overflow`, `nine_run_overflow`, `nine_flank_carries`, `nine_flank_table`. Entry carries are derived from the actual neighboring nonnine coefficients. |
| Theorem6, central and noncentral return obstructions | `neutral_extreme_core`, `central_nine_obstruction`, `central_nine_fixed_time`, `no_unbounded_central_nine_return`, `nine_return_requires_opposite`; ordinary wrappers `ordinary_central_nine_obstruction`, `ordinary_no_central_nine_return`, `ordinary_no_unbounded_central_nine_return`, `ordinary_neutral_return_requires_opposite`. |
| Theorem7, overflow boundaries and exact maximal descendant | `nine_overflow_boundaries`, `nine_opposite_overflow`. The general signed formulas precede the opposite-class specialization, so both orientations are covered. |
| Theorem7, conditional nonoverflow absorption and arbitrary-duration budget | `maximal_run_exists`, `nine_descendant_exists`, `nine_no_overflow_absorption`, `spacer_transition_balance`, `spacer_growth_budget`, `spacer_positive_growth_iff`, `ordinary_spacer_growth_budget`. |
| Theorems3–4 and7, displayed short controls | `short_controls_valid`, `exact_control_seeds`, `singleton_and_interfaces`, `sharp_core_controls`, `actual_absorption_control`, `actual_absorption_maximal`. |
| Theorem8, both exact refutations | `bulk_cycle_palindrome_counterexample`, `bad_guard_trace`, `bad_guard_flanks`, `bad_guard_maximal_runs`, `bad_guard_integer_counterexample`; all literal rows have the ordinary bridge `wordSeed_orbit_trace`. |

## Sharp protected cores and return restrictions

For an actual band `[a,b)` with regular symbol `s != 9`, the protected interval after `m` additions is

\[
[a+m,\;b+K_m-m),\qquad
\text{length}=(b-a)-2m+K_m.
\]

Its value is the `m`-fold regular bulk iterate. Coefficients outside the designated source band can be arbitrary admissible symbols, including nines. The formula is a guaranteed core; it does not identify the whole maximal descendant run.

For a target band `[c,f)`, the finite return theorem assumes only the endpoint inequalities `c <= a+D`, `b <= f+D` and the explicit sufficient source length `a+2*m+2*D < b`. It constructs a point in the intersection of the target band and the protected core. The unbounded-family version obtains that length from the family itself. It does not assume an intersection or a phase return.

For positive return time, the complete ordered possibilities are fixed labels0 and18; labels6 and12 with `2 | m`; or labels2,4,8,10,14,16 with `6 | m`. Odd regular labels cannot return. The separate unordered complementary-pair theorem permits a label exchange: the pair `{6,12}` returns at every time, whereas the other three complementary pairs require `3 | m`. These statements concern the label dynamics and the stated actual band returns; they do not assert existence of a finite palindrome-avoiding template.

For even base `b >= 2`, the scalar corollary proves the source's exact residue formula and least period. It is explicitly a bulk arithmetic result. The new sharp finite-word core and ordinary wrappers are decimal.

## Neutral runs and the precise spacer guard

For actual paired entering carries `x,y`, a nine-run has value `9*(2-x-y)` throughout its unchanged-width image, or after deleting its first position on overflow. If the source band is central, the two entries are the same actual carry. The proof propagates the resulting fixed extreme0 or18 through the remaining actual steps and locates it at the actual new midpoint. Any nonempty central nine interval would intersect that extreme core. This gives the fixed-time unbounded-family exclusion with no restriction on the exterior.

For an internal maximal nine-spacer with opposite flank classes and length at least two before overflow, the exact next maximal spacer is `[a+1,b)`. Its new neighboring values are `H(p)` and `H(t)`, where `H` adds10 to a low coefficient and subtracts10 from a high coefficient. The proof establishes that both neighbors differ from9 and that their classes flip. The exact loss is one cell.

Without overflow, the whole current interval survives. The maximal target run containing a retained position can absorb different numbers of cells on its two sides. `SpacerTrack` records actual maximal runs at every time, the opposite-class guard at every transition, the minimum pre-overflow length, and selection of the actual surviving descendant. The existence theorem proves that such a one-step descendant is available under those conditions. The track contains **no length-balance premise**.

The resulting equation is

\[
N_m+K_m=N_0+\sum g_{\mathrm L}+\sum g_{\mathrm R},
\]

where the gains are the actual changes of the maximal endpoints on nonoverflow steps. Positive growth is equivalent to total absorption exceeding the actual overflow count. The package does not infer that a nonoverflow step preserves opposite flank classes; the exact source counterexample demonstrates its failure.

## Exact ordinary controls

Every displayed short coefficient word has a checked admissibility proof and an explicit canonical realizing integer. The literal singleton and complementary-interface examples, both sharpness witnesses, and the two length-three spacers that each grow to length five are checked using the same actual normalizer as the universal proofs.

The first refutation is the actual nonpalindromic integer `15`, with column word `[6,6]`, zero carries and palindromic successor `66`, despite the regular two-cycle of its symbol. The second uses the source's realization of the rejected guarded-spacer word:

\[
10499990105000000
\longmapsto10500040214999401
\longmapsto20999981418999902.
\]

The first two integers are proved nonpalindromic and the last is proved palindromic. Its full carry and output vectors, two successor coefficient rows, maximal spacer intervals and change to low/low flank classes are checked. This proves a palindrome first occurs on the second ordinary addition, not merely in an abstract row model.

## Validation and exclusions

All ten modules compile under Lean4.19.0 with the repository's existing `Std` foundation. Independent `lean4checker` replay passed for all ten modules. A fresh audit of all 58 registered endpoints passed: every declaration uses only `propext`, `Classical.choice` and `Quot.sound`, or no axioms for closed finite checks. No admitted proof, custom axiom, native decision shortcut or unsafe definition occurs in the package. The new compiled proof artifacts total about7.3MiB.

Independent read-only comparison of all ten modules against the stated REPORT220 source scope also passed, including actual carry/reflection offsets, the sharp core interval, derived return overlap, maximal spacer descendants, all ordinary canonical bridges, and both exact counterexamples. No duplicate compilation was used for that semantic review.

The package does not convert the appendix's1000-step diagnostic continuations, bounded census totals or hashes into universal claims. It supplies no growing return construction, perpetual spacer persistence without the per-phase guard, unrestricted finite-orbit exclusion, or resolution of a decimal Lychrel instance. The source's remaining construction question is retained.
