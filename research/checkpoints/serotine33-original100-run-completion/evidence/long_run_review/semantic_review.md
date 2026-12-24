# Independent review: long nine-run interval 和 grouped completion

**Semantic/specification review PASS: no blocking defect found. Grouping-identity review PASS.** The mathematical review binds `LongRunSecondScalar.lean` SHA256 `342e284d7dabffbb42b4b852128af05419eb11c73a2f56f3e620713e60447bf9` 和 final `LongRunPhysical.lean` SHA256 `2558119aa91eeb37dd3ba21efebe3db028dcf61abea757b646ecbfc3f63f9bf2`.

The aggregate identity review binds `RunCompletion.lean` SHA256 `407780cda675065dba226113854893c7a89a512b8921ba98073ea78a262bdc84`,38698 bytes. These inputs were submitted as uncompiled source. **This review does not claim compiler, kernel-replay, or imported-audit acceptance.** No native execution, finite enumeration, or new mathematical experiment was performed by this reviewer. Native acceptance is recorded separately by the owner.

## Scalar interval 和 the actual exterior carries

For the original maximal nine run `[a,b)`, put `u=q(a-1)`, `v=q b`, 和 `r=nextColumns q L`. The first-overflow row has width `L+1`. The exact shape equations give `r(a)=U=runEndpoint u v`, `r(b)=V=runEndpoint v u`, 和 strict interior value `I=runInterior u v`.

There are `n=b-a-1` strict interior cells. Thus an original run of length at least2 gives n>0, 和 the closed output interval `[a,b]` contains n+2 positions. The scalar module retains the actual exterior values

```
alpha = carry r a
beta  = carry r (L-b).
```

The row width is L+1, so reflection is `i -> L-i`. The beta index is exactly L-b. It is not the reflected index for the original widthL row.

`repeatCarry w n c` abbreviates accepted `IncomingCarry.carryIn (fun _ => w) c n`. Its bounded 和 neutral-nine transfer results directly reuse the accepted API. No independently defined recurrence is substituted for actual carry propagation.

At the left endpoint, the opposite inlet crosses the mirrored V coefficient 和 then n interior cells. At the right endpoint, the opposite inlet crosses U 和 n interior cells. At `i=a+1+j`, it crosses j interior cells from the left 和 n-1-j from the right. The definition therefore has exactly these three groups:

```
image U alpha (repeatCarry I n ((V+beta)/10)) <= 9
image V (repeatCarry I n ((U+alpha)/10)) beta <= 9
forall j<n,
  image I (repeatCarry I j ((U+alpha)/10))
          (repeatCarry I (n-1-j) ((V+beta)/10)) <= 9.
```

This preserves every interior obligation 和 both actual exterior inlets.

## Bounds, positive interior, 和 exact guard scope

`local_long_run_small_iff` retains u,v<=18, u!=9, v!=9, alpha,beta<=1, 和 n>0. Endpoint bounds 和 binary post-endpoint carries are established before each transfer helper is used. No missing admissibility hypothesis was found.

The source proof's four flank cases have the following interpretation:

| Flanks | U,V,I | Exact surviving condition |
|---|---|---|
| u<=8, v<=8 | 9+u,9+v,18 | None for positive interior. |
| u<=8, v>=10 | 10+u,v-10,9 | u<=4; v<=13 or v=14 with beta=0. |
| u>=10, v<=8 | u-10,10+v,9 | v<=4; u<=13 or u=14 with alpha=0. |
| u>=10, v>=10 | u-9,v-9,0 | Each flank<=13, or that flank=18 with its corresponding exterior inlet1. |

The n>0 hypothesis is necessary 和 explicitly present. For I=9, it supplies an interior cell in the necessary direction. For I=18, it supplies the impossible small image. For I=0, at least one zero coefficient resets the carry before the opposite endpoint. Interior cells immediately next to a boundary may still receive a nonzero binary carry; the proof bounds these values rather than incorrectly setting them all to0.

The public iff concerns a bounded scalar interval with its displayed inlets. It does not assert that arbitrary scalar inlet assignments are realizable by a complete physical word. The physical theorem instantiates the same four guard arguments with actual values.

## Reflected constant interval

`constant_interval_transfer` combines accepted `carryIn_congr` 和 `carryIn_actual_interval`. The incoming carry at the selected start remains the actual one.

`run_low_carry` starts at a+1, immediately after U, 和 transports m interior coefficients subject to a+1+m<=b.

`run_high_carry` starts at L-b+1, immediately after the mirrored V. Its j-th interval index is L-b+1+j. Reflection gives b-1-j, which lies strictly between a 和 b because j<m 和 a+1+m<=b. The same bounds, with b<L, put every symmetry application inside the L+1-wide row.

For all n interior cells, a+1+n=b yields

```
L-b+1+n = L-a.
```

This is exactly the right inlet at output a. For the interior output a+1+j, j<n yields

```
L-b+1+(n-1-j) = L-(a+1+j).
```

The natural-number subtractions are controlled by the explicit interval bounds. No reflected cell is added or omitted.

## Generic adapter 和 original100 composition

`nongrowth_run_small_values_iff` retains the exact symmetric row r, its actual outgoing carry0, the endpoint values, 和 the constant interior. Its `next_column_eq_image` application uses widthL+1 和 right carry `carry r (L-i)`. This expression-level correspondence does not need a separate coefficient bound or binary-inlet assumption.

The generic condition a+1+n=b permits n=0, an endpoint-only interval. That case is sound: both transfers have length0 和 the interior quantifier is empty. The scalar long-run classification is applied only after the original long-run assumption supplies n>0.

`overflow_long_run_second_iff` obtains r from the actual first overflow, uses the exact shape equations, derives its symmetry/bounds from the accepted overflow API, 和 supplies both binary exterior carries from that same r. Its exact iff covers second-output positions `[a,b]`. It does not turn one local guard into complete second-output smallness or a whole palindrome.

## Final canonical consumers 和 body grouping

`canonical_hundred_long_run_guard` retains canonical n,d,L, all three actual terminal carries1,0,0, a palindrome at `orbit n 3`, 和 the same maximal internal long run. It obtains complete second-output smallness from `canonical_hundred_palindrome_iff_small`, restricts it to `[a,b]`, then applies the local iff.

`actual196_hundred_long_run_guard` specializes that theorem at `orbit 196 t` 和 uses the accepted orbit_add pattern to connect time3 with t+3. `canonical_hundred_long_run_obstruction` applies the contrapositive to the same fully applied guard. The guard's u,v,alpha,beta arguments retain their grouping; beta remains `carry (nextColumns (columnSum d L) L) (L-b)`.

These are necessary actual-history restrictions 和 the corresponding conditional obstruction. No source occurrence, first-hit claim, independent port selection, or whole-palindrome converse appears.

The earlier physical source SHA256 `ba83463130658eaecc188053f74d67f0ae3920723bb237dc7c2b0821fad06f39` is preserved at `work/verification/LongRunPhysical/drafts/LongRunPhysical.pre_consumers.lean.txt`. Its complete proof-body prefix, before the old axiom-print block, is byte-identical in final2558119a. The three consumer bodies 和 their axiom-print commands follow that prefix.

## Independent RunCompletion identity check

`check_grouping.py` reads the frozen components 和 the aggregate; it does not run the builder or Lean. The actual command was

```
python3 work/long_run_review/check_grouping.py
```

It exited0. The source comparison found:

- Six exact frozen components,38209 source bytes before grouping.
- Twenty-one public theorem endpoints, nine private theorems, 和 eight definitions/abbreviations.
- Every component body matches its aggregate section after removing import lines 和 exactly the three documented status-comment replacements, each occurring once.
- Every internal import is resolved by an earlier aggregate component. All other imports appear in the aggregate header.
- Every mathematical declaration 和 proof body is unchanged. No extra aggregate content appears outside the exact header, section delimiters, 和 compared bodies.
- `RunCompletionAudit.lean` contains exactly the expected21 #check/#print pairs for the same endpoint list.

Four original100 imports (`NineBoundary`, `NineRunProfile`, `NineRuns`, `Scalar`) match current source/object/log bytes to their existing successful SAME-object replay receipts. `IncomingCarry` matches its exact reused source/object/trace, accepted commit92af573a93dc23479019fd189ca711318fb086a1, full receipt8a128e9d, 和 kernel keyf74c9011. `Std` is bound to the pinned Lean4.19 source/object identity. These are reuse-identity checks, not new dependency replays.

The complete hashes, component counts, accepted-import identities, receipt paths, 和 exact comparison results are saved in `grouping_review.json`, SHA256 `b09fce3f6d7e34ca11b2f53fd1deadda13e26ce4f5613ae83115eee93393aaa6`.
