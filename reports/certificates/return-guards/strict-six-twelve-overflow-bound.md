# REPORT_218 section2: strict overflow bound for every accepted6/12 certificate

## Complete public theorem

`PaperSaturated612.checked_strict_clock_bound` takes only an original `Agent109.Cert.Certificate`, proof that the unchanged original Boolean checker accepts it, and the condition that its initial phase is6 or12. It proves

\[
2\Gamma<P,
\]

where `Gamma` is exactly the original `Agent110.Accounting.totalGam` and `P` is the original number of states. The theorem has no block-width cap, period cap, maximal-trimming hypothesis, positive-gain assumption, supplied carry schedule or separate admissibility premise.

`checked_integral_clock_bound` also proves that `P` is even and gives

\[
2\Gamma\le P-2.
\]

Both the signed accounting sum and the original natural `carryCount` are covered. `saturated_612_rejected` gives the direct Boolean conclusion `check cert=false` whenever the initial phase belongs to the specified family and equality `2*Gamma=P` holds.

This completes section2 of `reports/certificates/return-guards/saturated-six-twelve-and-signed-cycles-paper.md`. The source's saturation and finite strip obstructions were already formalized separately. The missing part was the construction of one common physical cut inside the changing outer run of an actual orbit arising from an arbitrary accepted certificate. This package derives that alignment and composes the existing exact results.

## Uniform reserve increase preserves the original checker

`exteriorMaximum` is the actual maximum of the exterior block lengths in the finite state list. Set

\[
W=\max_{i<P}|B_i|+2.
\]

`exterior_before_cut` proves `|B_i|+2<=W` at every original phase.

`rebound cert` retains every original state and all four original trimming coordinates. It changes each outer lower bound from `lo_i` to `lo_i+W+1`; the inner lower bound is unchanged. Adding the same constant on both sides of every cyclic outer-bound inequality preserves the inequality. All phase, block, safety and inner-bound conditions are copied exactly. `rebound_valid` and `rebound_accepted` therefore prove validity and acceptance for this explicitly constructed certificate.

The displayed period, phase blocks and actual terminal carry of each state remain definitionally the same. This uniform reserve increase is a convenient sufficient form of the source's prefix-deficit construction. It supplies the same fixed cut for the whole actual orbit without requiring a separate formula for the accumulated run gains.

## A genuine ordinary orbit at the exact cyclic phases

`TemplateAt` records an actual integer's complete ordinary pair word as the original template at one specified phase, together with both original lower-bound inequalities. It does not assert a recurrence as part of its definition.

`template_at_step` applies the existing actual template-step theorem and the literal original trim equations. It derives the represented successor and its two lower bounds from `LocalOK`. `template_at_orbit` iterates this exact result and retains the precise index `t % P`; it does not replace the orbit with an unrelated symbolic transition sequence.

`realized_start` applies accepted-check automatic admissibility. The existing theorem supplies the correct symmetric center with even possible middle coefficient and the positive exterior condition. The existing `template_realized` theorem then constructs an ordinary integer at the initial phase with the chosen lower-bound lengths. Thus the final exclusion needs no additional realizability hypothesis.

For the rebound certificate, every represented outer run is longer than `W`. Since every exterior ends at or before `W-2`, the same two positions `W-1` and `W` lie inside the outer run at every time. `represented_cut` proves both literal coefficients and the strict actual-width inequality. `common_fixed_cut` constructs the ordinary seed and proves these conclusions at every iterate.

The argument permits zero total gain in either band. It uses the pointwise checker guards to preserve sufficient reserve, so neither strictly increasing run lengths nor positive net drift is smuggled into the alignment theorem.

## Actual indexed carries and folded widths

`norm_terminal` identifies the original pair-returning normalizer's second component with the established scalar `terminalCarry`. `norm_column_carry` then identifies it with the actual indexed decimal carry at the finite word's width.

`represented_clock` applies the original `norm_template` theorem to an actual represented integer. Its terminal carry is exactly `gam` of the represented state. The result is derived from normalization of the complete word, including all finite blocks and both reflected sides.

`ordinary_folded` proves that the original `iterPairs` dynamics has the same width and every in-range coefficient as the ordinary integer orbit's pair words. It reuses the established exact list/index transition identities. `ordinary_folded_clock` transports the terminal carry across that full in-range agreement.

`common_fixed_cut_with_clock` combines those statements: one constructed ordinary orbit retains both common columns at the correct phase, and every actual terminal carry is the original certificate carry at that phase.

## Saturation derives the alternating itinerary

Assume equality `2*Gamma=P`. Accepted-check admissibility supplies the positive initial exterior needed by the existing exact three-column projection. `certificate_closed_prefix_path` constructs the actual closed prefix path and retains the certificate's actual overflow on every edge. `path_total_eq_totalGam` identifies the projected count with the original accounting sum.

`saturated_clock_profile` applies the existing checked saturation theorems to that constructed path. It derives `8|P` and the concrete parity pattern

\[
\gamma_{t\bmod P}=(r+t)\bmod2
\]

for a derived `r` in the eight-state clock. Extending the pattern to all ordinary times uses the proved period divisibility. The clock is never chosen freely or inferred merely from its numerical average.

`saturated_shifted_clock` chooses `k=r % 2`, so `k<=1`, and proves

\[
\gamma_{(k+t)\bmod P}=t\bmod2.
\]

After shifting the constructed ordinary seed by zero or one genuine addition, every even transition therefore has terminal carry0 and every odd transition has terminal carry1.

## The6/12 phases are derived separately

The actual original phase rule is `c' = tOf(c)+tOf(c)`. `phase612_step` checks that this sends6 to12 and12 to6. `certificate_phase_sequence` then derives the exact all-time phase sequence from each original `LocalOK` phase equation, retaining cyclic indexing.

`certificate_612_period_even` derives evenness of the displayed period by returning that phase sequence to its initial value. It does not assume the overflow clock is saturated.

`certificate_phase_pairs` proves that at any temporal offset the two paired phases are consistently either `(6,12)` or `(12,6)`. This statement is independent of the clock derivation. Combining the two genuine conclusions after the derived offset yields precisely the phase/clock combination required by the finite strip theorem.

## The exact finite contradiction

`shifted_folded_cut` transports the common physical cut, its two coefficients, the complete width and the actual terminal carry to the shifted `iterPairs` orbit. Every high-index calculation in the existing carry-strip theorem consequently uses the current actual width.

The initial folded word is the pair word of the shifted ordinary integer. `pairWord_admissible` gives the original admissibility predicate from this canonical representation and the already proved positive width. The cut satisfies `0<W<L` at that initial time.

Set the finite paired duration to `D=2W`. The derived clock gives the exact original `Alternates` hypothesis. The derived two-column coefficients give the exact original `Band` hypothesis, in one of the two allowed orientations. Neither predicate is an independent assumption of `saturated_612_impossible`; both are constructed from the accepted certificate.

The established endpoint

```
P196.Agent4.TemporalStrip.ActualWord.actual_band_duration_bound
```

then yields

\[
2W\le2W-1,
\]

which is impossible. This is a finite exact carry argument on `4W` ordinary transitions, with `W` derived from the maximum exterior length. It is not a finite empirical replay.

Finally, the already checked ordinary exterior budget supplies `2*Gamma<=P`. Equality has just been excluded, proving the strict inequality. Combining that strict inequality with the independently derived even period gives the exact integral improvement by2.

## Module map and verification

| Module | Contribution |
|---|---|
| `Rebound` | Exact maximum exterior, original guard increase, numeric realization, phase-indexed ordinary orbit and the common physical cut |
| `Orbit` | Original list/index carry identity, exact folded widths/columns and actual terminal clocks |
| `Clock` | Prefix-derived saturated alternation, offset at most1, exact6/12 phase sequence and even period |
| `Strip` | Actual shifted finite strip and contradiction at duration2W |
| `Main` | Strict original-checker overflow bound, exact integral form and Boolean rejection |

The registry has five modules and19 fully qualified endpoints, rooted at `P196.Periodic.ReturnConstraints.Saturated612.Main`. All compile with Lean4.19.0 and the existing standard-library-only repository. Printed axioms are restricted to `propext`, `Classical.choice` and `Quot.sound`. Independent read-only semantic review passed for all five modules against the complete source proof, including zero-growth and ordinary-width cases. The repository gate and independent kernel replay are required before publication.

This theorem excludes only the saturated subfamily of accepted6/12 certificates. It supplies no accepted unsaturated certificate and does not transfer the scalar strip obstruction to the separate six-phase family. It constructs no decimal Lychrel witness and proves no assertion about the infinite orbit of196.
