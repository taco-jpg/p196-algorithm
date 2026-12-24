# Exact middle computation inside the nonfull B shell

Status: source reviewed; Lean compilation, official kernel replay, 和 imported axiom audits are pending. No P196 verdict is asserted.

Let `k = m + 4`, `L = 2*k + c`, with `c >= 1`. The accepted actual-predecessor theorem for a B prefix supplies the SAME canonical row at time `t-1`, with full width `L`, zero final carry, 和 prefix

`S_m = [5,15] ++ replicate m 9 ++ [15,5]`.

Canonical uniqueness identifies its complete successor with the supplied actual row at time `t`. Thus every successor coefficient, including both reflected positions in each sum, belongs to the original history.

The prefix `S_m` has carry 1 immediately before its last coefficient 5, 和 carry 0 immediately after it. Its last successor prefix coefficient equals 11. The ordinary nongrowth emission formula at this position is

`(5 + 1) % 10 + (5 + b) % 10 = 11`,

where `b` is the actual carry at the opposite inner boundary. The canonical carry bound gives `b <= 1`; therefore `b = 0`. Both inner boundary carries are consequently zero, at positions `k` 和 `k+c`.

Write `r i = q (k+i)` for the original middle coefficients. The accepted arbitrary-interval carry theorem gives

`carry r i = carry q (k+i)`

because the entering carry is zero. The corresponding output theorem gives

`output r i = output q (k+i)`.

The exiting carry is also zero, so the middle computation has exactly its fixed padded width `c`. For every `i<c`, the reflection identity

`k + (c-1-i) = 2*k+c-1-(k+i)`

identifies both terms of the successor column sum. Hence

`nextColumns r c i = nextColumns q L (k+i)`.

When `q = columnSum e L`, this SAME `r` is the column-sum word of the padded middle digits `i -> e(k+i)`. No choice of a new independent input word occurs.

The resulting `MiddleHistory` retains the actual predecessor, its canonical representation, full carry, original S prefix, every full successor coefficient, both boundary carries, the exact middle input, 和 every middle successor coefficient. The middle may have leading zeroes; no canonical-middle assertion is needed or made.

Lean endpoints:

- `P196Research13.BMiddleProjection.zero_boundary_middle`
- `P196Research13.BMiddleProjection.same_middle_column_sum`
- `P196Research13.BMiddleActual.actual_B_middle_contract`

The general middle contract requires only positive actual time, the stated canonical width, 和 the B prefix. It does not assume a palindrome or a first hitting time. Those additional restrictions remain available for downstream applications.
