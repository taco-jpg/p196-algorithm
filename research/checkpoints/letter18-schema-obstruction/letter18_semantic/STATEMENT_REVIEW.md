# Independent semantic statement review

**Verdict: PASS.** No semantic gap, incorrect quantifier, or off-by-one error
was found in the two inspected sources. This review performed no compilation,
kernel replay, or numerical research execution. Existing compiled results were
treated as established; this review checked their statements and application.

## Exact source reviewed

| File | Bytes | SHA-256 |
|---|---:|---|
| `Inserted18Columns.lean` | 1,277 | `6df6cdd15e9f702dff74ac9555ca1e935765ce90d37bd0dea5cb5e7b40358452` |
| `Inserted18FiniteHorizon.lean` | 3,723 | `08484c7f1f6087c40a53ce2c210e13edcde89b464efad96860ef3a6fb3a7f4ce` |

The review also read the original definitions and supporting statements in
`P196.FoldedDFAMonitor.FinitePrefixCertificate.Core`,
`P196.Agent1Pr104Repair.DecimalSafeRuns`, and
`P196.Foundations.LychrelDigitSums`. In particular, it checked `Ready`,
`fullCoefficients`, `width`, `columns`, `Canonical`, `Admissible`, `BadWord`,
`orbit`, `iterPairs`, `iterPairs_representation`, and
`iter_not_palindrome_of_run`.

## Time indexing

`Lychrel196.orbit n 0 = n`; `orbit n (k+1)` performs one additional
reverse-and-add operation.

The reused `DecimalSafeRuns.iter_not_palindrome_of_run` takes a run of
`1 + 2*t` columns in the starting representation and concludes:

```lean
¬ Palindrome (orbit n (t + 1))
```

Therefore `m ≥ 1 + 2*R` correctly excludes positive times `1,...,R+1`.
It makes no assertion about time zero. This distinction is necessary:
an all-nine realization may initially be a palindrome.

The contraposition is also correct:

```lean
Palindrome (orbit n (t + 1)) → m ≤ 2*t
```

Equivalently, a positive-time hit at time `k` requires `m ≤ 2*(k-1)`.
The underlying column obstruction is a forbidden *predecessor* pattern;
the additional numeric step in `t+1` is intentional.

## Exact representation and width

The inserted paired half is exactly:

```lean
pre ++ List.replicate m 18 ++ suf
```

The original center is retained. `fullCoefficients` appends the center slot
and the reversed complete paired half. The physical width is therefore:

```text
2 * (pre.length + m + suf.length) + center.toList.length
```

The column adapter selects precisely the interval
`[pre.length, pre.length+m)` within that full width. It does not crop the
suffix, alter the center, select a normalized surrogate, or use an infinite
padded width.

The numeric theorem's `Canonical` hypothesis fixes that exact width,
bounded decimal digits, a nonzero leading digit, and the represented numeric
value. Its representation hypothesis identifies every physical column with
the complete inserted folded word. Values beyond the physical width remain
irrelevant, consistently with the original definitions.

## Why `Ready` is not a missing premise

The numeric theorem does not assume `Ready`: its canonical decimal
realization and complete column equality already provide the required
`Admissible` premise through the established normalization bridge. The proof
explicitly constructs that premise. No unsupported realization assumption is
hidden in this transfer.

The initial block can have length zero in the general adapter; the safety
theorem's size premise makes it positive whenever the safety conclusion is
used. The run endpoint remains within the full physical width in every case.

## Quantifiers and actual-substitution scope

`realization_safe_prefix` applies to every canonical realization of the
specified inserted word. It does not assert that every arbitrary choice of
prefix, suffix, and center admits a realization.

`no_uniform_bounded_termination` correctly negates the claim that every
sufficiently large insertion length has some canonical realization reaching
a palindrome within one fixed positive horizon. Its chosen length
`M + 1 + 2*R` satisfies both the eventual-length threshold and the safety
threshold. Allowing a different realization for each length does not weaken
the obstruction, because the safety result applies to every realization.

For an actual-196 folded input, splitting its paired half at a fixed cut and
retaining its center yields the stated substitution. The theorems apply to
canonical realizations of those substituted words; they do not place those
realizations on the actual-196 orbit.

No statement produces one fixed integer surviving all horizons, proves
all-time safety, establishes transition-18 noninjectivity, or constructs a
positive DFA certificate. The reviewed README preserves these qualifications.

## Novelty boundary

This is an exact semantic adapter from literal folded-word insertion to an
established finite-run theorem. It is not a new proof of run persistence.
The scope is independent of the syntax of transducer-loop certificates or
the implementation of an insertion search.

## Review provenance

Review performed by the `lean_environment` child of Serotine researcher 530.
The review used read-only source inspection and source hashing. No accepted
proof was recompiled or replayed, and no source was changed during review.
This file records the completed review for the parent's additive checkpoint.
