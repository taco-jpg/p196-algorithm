# Four-row tail-eighteen sixth-column continuation

This checkpoint belongs to claim `p196-531-o100209-sixth-column-two-arm-continuation/f1`. It continues the accepted P9/Q/R profiles on the same four canonical rows. It performs no predecessor search, rank search, or provider replay.

## Exact scope

Let the canonical digit rows `r,q,p,o` represent the same positive-seed reverse-and-add orbit at times `t-3,t-2,t-1,t`, with `t >= 4`. Their widths are `R,Q,P,O`. Assume the actual O column-sum prefix is `[10,0,2,0,9]`, the actual Q terminal carry is one, and the actual Q column sum at index four is eighteen. All indices below refer to column sums, not the digit rows themselves.

The accepted O3 result supplies P prefix `[9,10,10,9,9]`, P low carry at five equal to one, and P reflected carry at five equal to zero. The accepted P9 grandparent composition supplies the same Q survivor profile and the same R profile with parameter equal to this actual Q fourth coefficient. No independently selected predecessor or tail parameter is introduced.

## Q/P scalar restriction

Set `x=Q[5]`, `y=P[5]`, `c=lowQ[6]`, `b=backQ[5]`, and `d=backQ[6]`. The tail-eighteen survivor arm gives `lowQ[5]=backQ[4]=1`. The actual Q-to-P growing map at index five gives

```
y + 10*(c+1) = x + 19 + b.
c = (x+1)/10.
b = (x+d)/10.
```

Admissibility gives `0 <= x <= 18` and `c,b,d <= 1`. The actual P reflected-column equation and `backP[5]=0` give `y <= 9`. The only alternatives are

| Q[5] | lowQ[6] | backQ[5] | P[5] |
|---|---|---|---|
| 0 | 0 | 0 | 9 |
| 9 | 1 | `backQ[6]` | `8 + backQ[6]` |

In the second row the displayed reflected carry is the carry of the same actual Q row. It is not a newly quantified choice. Also, `P[5]=9` forces `backP[6]=0` by the same reflected-column equation and the bound on its output digit.

For a direct scalar proof, when `c=0`, `x<=8`, hence `b=0` and `y=x+9<=9`, so `x=0`. When `c=1`, `x>=9` and `y=x-1+b`. If `x>=10`, the reflected transition forces `b=1`, contradicting `y<=9`; therefore `x=9`, `b=d`, and `y=8+d`.

## Coupled R restriction

Both R-profile arms at Q-tail eighteen have `backR[5]=1`. The lower arm has R prefix `[9,0,9,10,8]` and `lowR[5]=0`; the upper arm has `[9,0,14,9,18]` and `lowR[5]=1`.

Set `a=R[5]`, `u=lowR[6]`, `v=backR[6]`, and `s=lowR[5]`. The actual nongrowing R-to-Q equation and transitions are

```
Q[5] + 10*(u+1) = 2*a + s + v.
u = (a+s)/10.
1 = (a+v)/10.
```

Together with `a<=18`, `u,v<=1`, and the preceding Q restriction, these give the following necessary alternatives:

| R first five coefficients | Q[5] | R[5] | lowR[6] | backR[6] |
|---|---|---|---|---|
| `[9,0,9,10,8]` | 0 | 10 | 1 | 0 |
| `[9,0,9,10,8]` | 9 | 9 | 0 | 1 |
| `[9,0,9,10,8]` | 9 | 14 | 1 | 1 |
| `[9,0,14,9,18]` | 0 | 9 | 1 | 1 |
| `[9,0,14,9,18]` | 9 | 14 | 1 | 0 |

The suggestion that `R[4]=18` alone would contradict `Q[5]=0` is not supported by these equations: that combination instead forces `(R[5],lowR[6],backR[6])=(9,1,1)`. The classification does not assert that any listed row occurs in an older actual history or on the orbit of 196. No existence witnesses are supplied in this checkpoint.

## Lean endpoints and verification

The source is `sources/P196/Direct196Nongrowth/FourHistoryTailEighteenContinuation.lean`.

- `raw_tail_eighteen_sixth_profile` has eighteen arguments. It consumes actual admissible rows, the two accepted correlated profiles, the actual Q tail, the P reflected carry, and both complete maps. Its conclusion is `QPSixth q p Q P ∧ RSixth r q R`.
- `canonical_o100209_tail_eighteen_sixth_profile` has twenty arguments. It consumes the same four canonical orbit rows at the stated times. Its conclusion retains the lower width bounds, `R=Q`, `Q+1=P`, `P+1=O`, all three exact `nextWidth` equations, all three complete maps, both accepted correlated profiles, and the sixth-column classification.

`audit/ImportedAudit.lean` saturates every argument and expands the new Q/P and R predicates, the accepted Q/R profiles, and the prefix lists. `PLAN.json` pins the sixteen imported source/object pairs and the compiler/checker binaries. Imported objects are read-only symlinks and are not recompiled or replayed.

Verification is complete: `RESULT.json` records strict compile, official same-object kernel replay, and the fully expanded imported statement audit, all successful. The accepted source is blob `25e098b125fa561c1f91fa098fcbb0db57455d83`; the accepted object is `d8d393995b40f16b97d18f89b0e5356a98f12fc3`. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the public endpoint axiom lists.

The first native attempt failed in the private Q/P scalar proof. Its exact source and failure log are preserved. A second source added explicit case splits on the three bounded binary carries, without changing any public statement or audit bytes; two compile attempts were externally terminated with SIGKILL and no Lean diagnostic. The final proof instead follows the direct `x<=8` versus `x>=9` argument above. It compiled in 15.179 seconds and its exact object replayed in 8.898 seconds. Filesystem exhaustion then blocked the audit receipt write before the compiler launched. The audit was run once from the unchanged source/object closure, using temporary receipt storage, and passed in 1.990 seconds. The completed receipt and audit evidence have been copied back to this checkpoint; the truncated receipt and all earlier failures remain preserved. No failed or killed variant is treated as established, and no accepted provider was recompiled or replayed.
