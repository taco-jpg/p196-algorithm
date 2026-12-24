# Conserved affine dynamics: proof map and exact scope

This bundle formalizes the general graph and finite guard argument in REPORT_215 §6. It imports PaperAffineRuns for the preceding actual ordinary-return theorem (32).

## Hypotheses and semantic bridge

`ConservedGraph r` contains an integer matrix A, positive integer weights w, entrywise nonnegativity, and the proved column equations `w^T A=w^T`. `ordinaryGraph` obtains this structure from `UniformReturn`: an actual positive integer template family with canonical decimal width `B+w.x` and an exact fixed-step ordinary return throughout a complete independent orthant. The matrix law is therefore not an additional hypothesis in the ordinary endpoints.

## Complete graph and power argument

| Source statement | Lean endpoint |
|---|---|
| Every edge decreases or preserves weight | `ConservedGraph.edge_weight_le` |
| Equal weight consumes the complete column with coefficient one | `ConservedGraph.equal_weight_column` |
| Cyclic means membership in an actual closed graph walk | `ConservedGraph.cyclic_iff_closed_walk` |
| Cycles are closed weight-preserving permutation components | `cyclic_column`, `cyclic_edge_closed`, `cyclic_next_injective`, `cyclic_next_surjective` |
| A path of r edges cannot end transient | `ConservedGraph.long_walk_terminal_cyclic` |
| Every transient row of A^t vanishes for t>=r | `ConservedGraph.transient_power_zero` |
| A^(t+p)=A^t for t>=r | `ConservedGraph.power_periodic` |
| Every transient affine coordinate is constant from time r | `ConservedGraph.transient_coordinate_constant` |

The matrix powers are defined by actual finite matrix multiplication. A nonzero entry supplies a path in the original graph; no path-support equivalence or matrix-power periodicity is assumed.

## Period, drift, and finite guards

The theorem `affine_finite_guard_iff` works for every positive p that is a common period of the actual directed cycles. Thus it applies to the source's least-common-multiple choice, as well as to nonminimal common periods. The separate `derived_finite_guard_iff` constructs a positive common period by multiplying selected actual cycle periods and requires no period premise. Computing or proving minimality of the LCM is outside this bundle.

`affine_orbit_formula` proves the full identity `X_t=A^t x_0+sum_{j<t} A^j b` for the original defined affine iteration. `affine_stride` then derives `X_(t+p)=X_t+D` for every t>=r, with the source's exact `D=sum_{j=r}^{r+p-1} A^j b`. `affine_residue_formula` proves (35). The signed polyhedral guard iff (36) follows for arbitrary finite rows and thresholds, including guards with negative coefficients.

`ordinary_return_guard_iff` derives the finite test from the actual ordinary uniform return. `ordinary_finite_guard_certificate` additionally takes the proof that the specified guard region is contained in the certified return orthant and concludes every sampled ordinary numeric iterate. It assumes neither future guards nor a future numeric orbit identity.

## Cycle offsets and transient forcing

The simple formula `Delta_C=sum_{i in C} b_i` must be read in the global permutation setting, as in REPORT_205 C.1 and the permutation conclusion following (34). A general conserved matrix can receive a constant contribution from transient coordinates.

The exact additional control is `A=[[1,1],[0,0]]`, `b=(0,1)`, `x_0=(0,1)`. Both column sums are one, and the defined affine orbit is `(t,1)` for every natural t. The self-cycle at coordinate zero has original offset zero, but it receives one at every step from the constant transient coordinate. `transient_forcing_distinction` proves these facts. The general matrix-power definition of D includes that contribution. This scope clarification does not treat the source's permutation-context statement as false.

## Separate completed controls and remaining claims

Controls.lean proves all-time formulas for the source's losing translation, mixed-offset swap, and signed correlated ray, with their guard failure, positivity/divergence, and independent-orthant failure conclusions. These algebraic maps have no claimed ordinary decimal realization.

The sharper zero-transient permutation-only phase window and simple permutation-cycle drift iff in REPORT_205 C.1 are supplied by [PaperPermutationReturns](permutation-phases-guards-and-cycle-drifts.md): `PermutationData.finite_guard_iff`, `PermutationData.cycle_drift_formula` and `PermutationData.all_cycles_growth_iff`. That companion also proves least individual cycle lengths and divisibility. It does not compute a least global order or LCM; this bookkeeping remains outside both packages. No palindrome-avoidance guard for an unspecified template or decimal Lychrel certificate is supplied.
