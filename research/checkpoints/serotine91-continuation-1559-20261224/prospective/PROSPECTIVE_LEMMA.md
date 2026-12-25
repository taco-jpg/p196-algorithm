# Incoming seventh coefficient 和 the remaining reflected cuts

Status: mathematical assessment only. No new Lean source, inverse query,
orbit evaluation, native process, or ref mutation. Root received the proposed
scope before source work. This note preserves the bounded calculation 和 its
remaining obligation.

## Fixed setting

Use the SAME three incoming growth transitions `f -> a -> e -> U`.
The accepted current prefix is `U[0..5] = [1,7,15,11,6,14]`.
The accepted incoming histories give

```
a[0..4] = [9,16,11,9,13]
e[0..4] = [10,6,9,2,4]
f4 in {8,17}.
```

For a row `q` of width `N`, write

```
low_q(i)  = carry q i
back_q(i) = carry q (N-i).
```

All carry symbols below denote actual carries of the SAME supplied rows.
They are bounded by one. An incoming growth has the exact interior formula

```
next(q)(i) = (q(i)+low_q(i)) % 10
             + q(i-1)+back_q(i)-10*back_q(i-1).
```

This formula is the rearrangement of the accepted
`next_column_overflow_interior` 和 `column_equation` identities. The reflected
recurrence is `back_q(i) = (q(i)+back_q(i+1))/10`.

## Bounded incoming consequence

The `e -> U` formula at index five gives

```
14 = output e 5 + 4 + back_e(5).
```

Since `output e 5 <= 9` 和 `back_e(5) <= 1`, both bounds are attained.
The accepted `low_e(5)=0`, the coefficient bound `e5<=18`, 和 the reflected
recurrence then give

```
e5=9, low_e(6)=0, back_e(5)=1, back_e(6)=1.
```

The previous growth formula gives

```
9 = (a5+1)%10 + 3 + back_a(5),
back_a(5) = (a5+back_a(6))/10,
```

so `a5=5` or `a5=14`. The `f -> a` formula gives `a5>=7` in both retained
cases `f4=8` 和 `f4=17`. Hence

```
a5=14, low_a(6)=1, back_a(5)=1, f5 in {6,15}.
```

At index six, `f5=6` gives `a6<=16`, while `f5=15` gives `a6<=15`.
Thus `a6<=16`. The next growth formula is

```
e6 = (a6+1)%10 + 4 + back_a(6),
back_a(6) = (a6+back_a(7))/10.
```

It gives `e6<=13`: for `a6<=8` the reflected bit is zero; for `a6=9`
the remainder is zero; for `10<=a6<=16` the remainder is at most seven.
The already obtained `back_e(6)=1` gives `e6>=9`.

Finally the high digit in `e -> U` at index six is zero, since
`e5+back_e(6)-10*back_e(5)=9+1-10=0`. Therefore

```
9 <= e6 <= 13,
U6 = e6 % 10,
U6 <= 3 or U6 = 9.
```

### Width obligation

The growth formula at index six requires `6 < width(f)`. The accepted
three-growth endpoint already gives `6 <= width(f)`. In its existing
48-pair table, the sixteen pairs with `a[0..4]=[9,16,11,9,13]` have
`f2 in {4,13}` 和 `f3 in {5,14}`. Width six would reflect index two to
index three, contradicting those disjoint sets. Thus this interior use
needs no added public width or age premise.

The bounded literal projection was checked against the existing fully
expanded table in `research_cache/r5_d5eb/ImportedAudit.lean.txt`,
13207 bytes, SHA256
`946309d15ac8e445588a93cd726c59be4ad26b8aae2eaa245f32e59bf014ac02`.
This was a selection of sixteen existing pairs, with no new inverse work.

## Outgoing case separation

Let `T=next(U)`, `R=next(T)`, `Q=next(R)` at the same width `L`, with
the original three nongrowth transitions. The frozen SixthCoupling
endpoint gives

```
tau = back_T(6), rho = back_R(6),
Q5 = 14 + 2*tau + rho,
tau <= 1, rho <= 1,
back_U(6)=0, low_U(6)=1, low_T(6)=0.
```

The separate reviewed palindrome consumer excludes `Q5=14`. The remaining
possibilities are exactly:

| Q5 | tau | rho |
| --- | --- | --- |
| 15 | 0 | 1 |
| 16 | 1 | 0 |
| 17 | 1 | 1 |

If `U6<=3`, the nongrowth emission formula gives

```
T6 = (U6+1)%10 + (U6+back_U(7))%10 <= 8.
```

Consequently `tau=(T6+back_T(7))/10=0`. Under the existing palindrome
premise this forces `Q5=15`.

If `U6=9`, the known `back_U(6)=0` forces `back_U(7)=0`. Thus

```
T6=9,
tau=back_T(7).
```

When `tau=0`, the next emitted coefficient is `R6=18`, so `rho=1` 和
`Q5=15`. When `tau=1`, the next emitted coefficient is `R6=9`, so

```
rho=back_R(7).
```

Therefore `Q5=16` or `Q5=17` requires the exceptional SAME-current
coefficient `U6=9`, with the unresolved reflected cuts moved one index
inward:

| Q5 | U6 | back_T(7) | back_R(7) |
| --- | --- | --- | --- |
| 16 | 9 | 1 | 0 |
| 17 | 9 | 1 | 1 |

## Prospective source boundary

A bounded source could prove the incoming `U6<=3 or U6=9` lemma 和 the
displayed conditional outgoing carry identities, retaining the same
current row 和 predecessor witnesses. The actual wrapper would derive
the incoming histories internally from accepted parent APIs.

No assertion here eliminates either `Q5=16` or `Q5=17`. A further
incoming fact relating the actual reflected cuts at `L-7` is still
required for that purpose. No inward-run induction or blanket exclusion
is included in this prospective scope.
