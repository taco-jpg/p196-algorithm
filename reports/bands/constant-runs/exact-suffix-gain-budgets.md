# Exact suffix gain budgets: statement-level proof map

## Source and exact boundary

Source: [REPORT_215 §4](../../boundaries/multiband/global-residues-and-affine-run-growth-paper.md), equations(24)–(27) and its five-row table. The arithmetic optimization theorem and all its rows are completely formalized. This package proves the sharp ordinary width and saturation implications after the source charge equations and the exact width increment are supplied. It does not pretend that assuming equation(24) proves the preceding arbitrary multi-band carry derivation.

The modulus associated with an integer coefficient a is `9 / gcd(abs(a),9)`. The coefficient list is the first label followed by signed consecutive differences. This retains negative differences exactly. No reduction to a positive-difference-only case is hidden in the definitions.

## Recursive optimizer

For positive moduli d1,...,dr, define R(r+1)=0 and Rj=dj*(R(j+1)/dj+1), with natural-number division. `leastAbove_min` proves this is the smallest multiple strictly above the next suffix. `optimalGains` takes consecutive differences.

| Source assertion | Lean endpoint |
|---|---|
| Smallest allowed next suffix | `leastAbove_min` |
| Constructed vector is positive and feasible, sum is the optimum, every feasible total is at least it | `exact_minimum` |
| Every suffix lower bound, simultaneously attained | `every_suffix_minimum` |
| Signed mod9 coefficient equation iff exact gcd divisor | `congruence_iff_dvd` |
| Whole-vector equivalence | `charges_iff_divisibilities` |
| Exact label-dependent minimum and all suffixes | `band_exact_minimum`, `band_suffix_minima` |
| Positive integer gains lose no information | `signed_to_natural`, `signed_gain_roundtrip`, `signed_exact_minimum` |
| All-unit exact total/vector and individual divisibilities | `unit_exact_optimum`, `unit_each_gain` |

The formalization does not claim a unique vector minimizes only the total. For moduli[9,3], both[6,3] and[3,6] have total9 and satisfy the constraints. `total_minimizer_not_unique` checks this distinction. The recursive construction uniquely selects its own simultaneous suffix minima, which is the paper's actual optimization argument.

## Actual ordinary width, not an assumed period budget

`actual_closed_outer_width_budget` telescopes the existing actual outer-column potential along `OverflowCarryNormalization.iterPairs`. When the actual outer column returns, the potential cancels exactly and gives `2*finalWidth <= 2*initialWidth + period`. It permits neutral columns and both overflow cases.

`actual_band_period_bound` takes the exact band width increment `finalWidth=initialWidth+2*sum(gains)` and the source charge feasibility premise, and proves `4*optimalTotal <= period`. This is the period consequence of the source equations, with the ordinary normalization map fixed rather than an abstract clock whose physical validity was assumed.

`actual_prefix_period_bound` also takes equality of the actual three-column prefix, initial width at least3, a period divisible by6, and an odd optimum divisible by3. If equality held in the basic bound, the actual width would be saturated. The pre-existing `P196.Agent4.WholeWord.actual_saturated_prefix_return` would then require divisibility by8, contradicting the odd optimum. The next multiple of6 gives the improvement by6.

`numeric_band_period_bounds` supplies a canonical decimal numeral for the actual integer orbit endpoint and transfers its literal prefix and width back to those actual normalization states. No arbitrary digit representation is substituted.

## Exact table

| Ordered labels | Moduli | Constructed gains | Basic period bound | Bound with actual prefix closure and period divisible by6 |
|---|---|---|---:|---:|
| [2] | [9] | [9] | 36 | 42 |
| [2,6] | [9,9] | [9,9] | 72 | 72 |
| [2,8] | [9,3] | [6,3] | 36 | 42 |
| [2,6,10] | [9,9,9] | [9,9,9] | 108 | 114 |
| [2,8,14] | [9,3,3] | [3,3,3] | 36 | 42 |

`exact_table_data` computes these finite data in the Lean kernel. `table_attains_minimum` proves actual arithmetic feasibility and optimality using the general theorem. `table_actual_period_bounds` and `table_actual_refined_bounds` supply the corresponding whole-word necessary conditions for arbitrary feasible gains, not only the displayed vector.

For arbitrary all-unit label lists, `actual_unit_period_bound` gives36r; `actual_unit_odd_period_bound` gives36r+6 for oddr under the same prefix and phase conditions. All individual positive gains are divisible by9 and at least9.

## What remains separate

The general multi-band normalization and charge telescoping that produce equation(24) still need their own complete bridge. A six-phase return cannot be assumed for labels in the separate6/12 cycle. This package explicitly requires the charge equations and, for the refined bound, divisibility by6. The arithmetic minimum does not certify any ordinary decimal return realizes it. Existence and indefinite repetition remain separate questions.

Build root: `P196.RunLengthDynamics.SuffixBudgets.Examples`. Registered modules:6. Registered endpoints:25. Finite reductions use `decide +kernel`; proof terms use only the repository-approved axioms. The complete publication gate also replays the new modules with `lean4checker` and checks every registered endpoint's axioms.
