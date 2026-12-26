> **English reading copy.** This is a translated presentation of [the preserved source](profiles-summary.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Complete-column consumer of the nongrowth adjacency certificate

## Exact mathematical scope

The module `P196.Actual196NongrowthAdjacency.Profiles` transfers the finite two-track certificate to the original decimal reverse-and-add operation. It keeps every physical column, including the centre at odd width. The theorem does not assume an even mirrored word or a fixed width bound.

Let `q₀` be a bounded symmetric coefficient profile of width `L`, let

```lean
q₁ = FoldedDecimal.nextColumns q₀ L
q₂ = FoldedDecimal.nextColumns q₁ L
```

and retain the actual conditions `carry q₀ L = 0`, `carry q₁ L = 0`. If `q₂ i ≤ 9` for every `i < L`, then every adjacent pair `q₀ i, q₀ (i+1)` with `i+1 < L` satisfies the original `Compatible` relation from `Basic.lean`.

The coefficient symbols and carry states are derived from these same functions. Each actual mirrored column uses

\[
\operatorname{state}_q(i)
 =\bigl(c_q(i),c_q(L-i)\bigr).
\]

The next inward state is literally `state_q (i+1)`. The actual low quotient is `c_q(i+1)`; symmetry and the actual high column equation give the high quotient `c_q(L-i)`. The two emitted digits sum to `nextColumns q L i`. Therefore the original `InverseFibers.Local` relation holds at every eligible index. Adjacent positions share the same middle state in both temporal layers.

## Ordinary integer and actual196 consumers

For a canonical decimal representation of an ordinary integer `n`, retain the three actual terminal-carry conditions at `q₀`, `q₁`, and `q₂`. If `step (step (step n))` is a palindrome, the existing canonical no-overflow bridges identify both intermediate decimal representations. The existing `step_palindrome_iff_no_overflow` theorem supplies `q₂ i ≤ 9` at every column. This is exported as `canonical_three_nongrowth_small` so later neutral-nine consumers reuse the same arithmetic.

`canonical_three_nongrowth_adjacent` then applies the complete-profile result. `actual196_three_nongrowth_adjacent` specializes it to `n = orbit 196 t` and a palindrome at `t+3`. First-hit minimality is unnecessary: the necessary restriction holds for any such actual three-step segment.

This constrains the three-nongrowth branch of a possible first palindrome. It does not establish that an excluded pair must occur somewhere in every future actual196 row, and it supplies no all-time invariant or P196 verdict.

## Public endpoints

- `actual_column_local`
- `profile_edgeB`
- `two_nongrowth_profile_adjacent`
- `canonical_three_nongrowth_small`
- `canonical_three_nongrowth_adjacent`
- `actual196_three_nongrowth_adjacent`

## Verification binding

Final source SHA256: `b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52`.

Final object SHA256: `6cc777bcb4d3fa84844b0d671830d0d9a449eb95fd324dd1124acfcd39e1061d`.

`profiles-verification.json` records strict Lean4.19 compilation, official replay of that same object, and an imported six-endpoint audit. The actual exits are all zero. The first three endpoints use only `propext` and `Quot.sound`; the canonical endpoints additionally use `Classical.choice`.

The initial source `a31cb09f...` passed the same checks before its canonical small-row intermediate was factored into a public helper for reuse. Its exact source and receipts remain separately preserved. Existing adjacent theorem statements were unchanged. The refactor receives no separate mathematical discovery credit.

The first attempt to recover the old `LychrelDigitSums` dependency by compilation was killed with exit137 before producing an object. Its log is retained. The exact original object and Lake trace were subsequently recovered. Their recomputed official replay key matches the original passed `active_full_92af_verification.json` report at commit `6af02bcebfdca15e2b510bf74dcbf7957a4ff44b`, Git blob `fe957dc781a172e73ced728f21e2f10a62d5a337`. `foundations-accepted-reuse.json` binds the source, object, trace, report, and key. No further dependency rebuild or replay was needed.

These records establish local exact-source verification. Canonical repository integration and its changed-source gate are recorded separately by the publishing owner.
