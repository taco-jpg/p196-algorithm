# HighSeventeenDoubleZeroMatchedFollowing: Actual408 proof repair

The revised Lean source preserves both public statements, all **30 + 31 explicit arguments**, the sole Foundation import, all options, both axiom queries, 和 the complete 5,010-byte imported audit. It replaces the proof bodies with scalar transition lemmas 和 explicit branch composition. The source has not been compiled.

## Selected source

| Role | Git blob | Bytes |
| --- | --- | ---: |
| Original source | a15b98453f9303d33bbea5c3b0eab16cf9592e22 | 19198 |
| Revised source | 2fb40a23f1812868accfac2f7af4dd9a6e1742ce | 45025 |
| Unchanged full audit | aa36c6d1a93c65f3f84f19eaa4a8fda9b88ff1a2 | 5010 |
| Foundation dependency | 8a865176625283648a8a20dd2411ed77670eb0a2 | 218799 |

The dedicated publication path is separate from the frozen Foundation177 component. No current source map, workflow, native scope or activation is changed.

## What the genuine failure establishes

The original `10-compile` process returned `-9`, with `timed_out=true`. Its exact elapsed decimal is `1163.761142829`; its process aggregate wall decimal is `1200.008947032`. The final attempt reports wall `1200.017829201` 和 measured child CPU `1172.3779299999999`. Both original group caps are 1,200. The old wall allowance is exhausted.

Both retained raw streams contain zero bytes 和 are explicitly partial. The stage result keeps `process=null`, `context_after=null`, `observed_axioms=null` 和 no endpoint credit. The separate complete process original is retained; it is not inserted into the original stage result. No failed-module object is present. The preceding three modules' completed triples remain in the original journal, with their separate admission owned by Root 和 its independent reviewer.

There is **no observed tactic location**. The concrete source-level risk is repeated global arithmetic over many columns, carry applications, maps, admissibility hypotheses 和 disjunctions. The original public proofs contain 79 `omega` occurrences, including index subproofs. The revised public proofs contain zero. Every remaining arithmetic solver has only scalar natural-number variables.

## Scalar proof structure

For one column, write `x` for its value, `l/u` for incoming/outgoing low carries, 和 `r/s` for current/following reflected carries. The private column predicate retains the original nine constraints. The nongrowing step adds exactly:

```text
y + 10*(u+r) = 2*x+l+s
```

There are 76 complete scalar column states. Twenty-eight small inverse lemmas each split only the two binary ports `u` 和 `s`, so each has exactly four explicit arithmetic branches. Seven chain classifiers compose those lemmas using exact equality rewrites 和 constructor terms.

For the growing predecessor, if `p=a` or `p=a+9`, with `1 <= a <= 8`, the previous column gives:

```text
p + low_next = a + 10*back_current
k + 10*u = x + a + r
a <= k+1,  k <= a+10
k=a+d and 1<=d<=8  ==>  x=d or x=d+9
```

These identities are proved in small scalar lemmas. The actual carry functions only instantiate already proved lemmas.

### Adjacent columns

| First k | Following k | Growing predecessor join |
| ---: | ---: | --- |
| 12 | 3 | Excluded by `6 <= 4` |
| 9 | 14 | Excluded by `14 <= 13` |
| 13 | 8 | Current m is 7 or 16; following m is 1 or 10 |
| 14 | 13 | Current m is 8 or 17; following m is 5 or 14 |

All four nongrowing chains force the following f value to 9, following b to 14, 和 its next reflected carry to 0. The two retained branches reproduce every original k/j/c/m value 和 every stated low/reflected carry equality.

### Third column

The original first public theorem is reused. In its k=13 branch, the growing bound is `k_third <= 11`; this excludes every additional scalar chain 和 retains f=1, k/j/c=9, b=0, m=8 or 17. In the k=14 branch, exactly the original three f=9 alternatives remain:

| Third k/j/c/b | Third m |
| --- | --- |
| 9 / 0 / 1 / 4 | 4 or 13 |
| 10 / 2 / 4 / 9 | 5 or 14 |
| 11 / 4 / 9 / 9 | 6 or 15 |

Both full public theorem headers 和 imported example callers are byte-preserved or compared after whitespace normalization where the original audit uses different spacing. The audit body itself is byte-identical.

## Verification 和 recovery

The focused executable source checker passed **257 checks on its first invocation**. It authenticates complete source bytes, parses both full interfaces, independently enumerates all scalar column states, composes the chains forward, validates the growing joins, reconstructs every inverse span in both directions, 和 reads the three failure originals losslessly. It does not invoke Lean, a native/actual reader, a decoder, an old source gate or any provider endpoint.

The full inverse retains two complete before/after pairs: the changed source 和 the unchanged audit. Its three positioned source spans cover the private proof layer 和 the two proof bodies. Both complete construction checkpoints are retained.

The new source needs a separately recorded native scope before execution. No runtime improvement, standard-axiom observation, kernel acceptance, object identity or fresh budget has been inferred from this source-only result.
