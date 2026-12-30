# Longer physical cap returns

The open 456-step original fixture transports its actual final seam with exponent gains 3 and 18.
Consecutive blocks may carry different seams; their exact ordinary orbits compose.
Any positive literal return period divisible by 76 yields the original all-time Lychrel conclusion.
The existing resetting-tile collar theorem supplies cap gluing for these longer periods.
Every finite checker requires the specified row count and the actual last-to-first edge.
For the existing spatial-three bulk, mass after lap j is r+3j modulo 9.
A right cap returning after n independent 228-step laps therefore requires 3 to divide n.
This necessary condition covers all widths and the three canonical spatial cuts.
Actual 684-row cap certificates have a direct checked all-time handoff, retaining 683-to-0.
The old physical mass law and six checked 38-step blocks are reused unchanged.
No cap witness, new primitive bulk, concrete Lychrel number, or P196 verdict is supplied.
Local Lean 4.19 compilation and official kernel replay passed; the repository gate remains separate.

## Exact hypotheses and active sources

[The 17-entry registry](../../../lean/registry.d/boundaries/periodic-caps/periodic-cap-return/PeriodicCapReturn.json) maps the three active modules: [OpenBlock.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/OpenBlock.lean), [Caps.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/Caps.lean) and [SpatialThree.lean](../../../lean/P196/Boundaries/PeriodicCaps/PeriodicCapReturn/SpatialThree.lean).

`N76PeriodicReturn.open_block` retains the actual seam at time 456 and proves exponent gains 3 and 18 from `a ≥ 2`, `k ≥ 2` and all 456 original edge checks. `literal_stream_lychrel` has a genuinely infinite premise: every complete literal seam edge must pass. A finite horizon alone does not discharge it. `literal_period_lychrel` derives that stream from a positive period divisible by 76 and every edge of the literal period, including the final-to-first edge; the chosen period need not divide 456.

For reset-tile cap gluing, `PeriodicCapReturn.lychrel_of_caps` also requires tile-word periodicity `(W (t % period)).word = (W t).word` for every time, together with both original `LeftCaps` and `RightCaps` predicates. `capsB_sound` and `lychrel_of_checked` use the exact finite row counts and complete original acceptance checks. These theorems retain `a ≥ 2` and `k ≥ 2`.

The spatial-three mass recurrence and `returning_right_laps_multiple_three` apply to each canonical cut `s : Fin 3`, with arbitrary finite cap width and independently indexed rows. They constrain a right return over `228*n` steps; `3 ∣ n` is a necessary residue condition, not cap existence or minimal attainable period. The 684-step cap and finite-checker consumers keep both caps, tile periodicity, exponent bounds and the true 683-to-0 edge. Their cut parameter is an arbitrary natural number, interpreted by the existing spatial-three tile.

[The intake checkpoint](../../../research/periodic/cap-returns/canonical-intake-20261224/README.md) preserves the standalone checked source/object/dependency scope and failed attempts. Its pending canonical-union wording records the original intake stage; the standalone receipt alone is not the current union receipt. No source proof, saved experiment or physical cap relation is changed by this organization.

Current canonical evidence: the [retained original report](../../../reports/boundaries/periodic-caps/return/evidence/verification.json) from [run51560865234](https://github.com/taco-jpg/p196-algorithm/actions/runs/51560865234), job159355525963, records final round 3 at source `485abd0364fe5188b996da7f0bf326c3b5fc8a7c`. Its `--changed56820` scope is 145 selected modules, nine groups and 385 endpoint entries, with 144 accepted cached replay keys and one fresh replay. It includes this three-module/17-endpoint package and the one-module/two-endpoint universal state constraint; it is not a three-module-only gate. The separately published [completion binding](../../../docs/audit/post_review_proof_binding.json) traces the final accepted keys to the three retained successful rounds without recompilation. [Current exact-source coverage](../../../docs/VERIFICATION.md#current-active-verification) is recorded separately from the unchanged standalone histories.
