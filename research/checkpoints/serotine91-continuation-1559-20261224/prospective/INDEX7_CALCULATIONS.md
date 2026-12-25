# Exact index-seven continuation when U6=9

Status: bounded algebra only, under the root-authorized continuation scope.
No new Lean source, inverse/orbit evaluation, native execution, or global
exclusion. This note extends `PROSPECTIVE_LEMMA.md` by one coefficient.

## Notation 和 inherited facts

Here `f,a,e,U` denote the SAME incoming paired column-sum words, of widths
`F,V,W,L`, with `V=F+1`, `W=F+2`, `L=F+3`. The three transitions
`f -> a -> e -> U` are growths. `T,R,Q` are the original three nongrowth
successors of `U`, at width `L`.

Write `low_q(i)=carry q i` 和 `back_q(i)=carry q (width(q)-i)`.
Every carry is an actual row carry, bounded by one.

The fixed current first six coefficients are `[1,7,15,11,6,14]`.
The previous bounded calculation gives

```
a4=13, e4=4, f4 in {8,17},
e5=9, low_e(6)=0, back_e(5)=back_e(6)=1,
a5=14, low_a(6)=1, back_a(5)=1,
f5 in {6,15},
a6<=16, 9<=e6<=13, U6=e6%10,
back_U(6)=0, low_U(6)=1.
```

The new hypothesis for this note is exactly `U6=9`.

## Incoming seventh coefficients

Since `9<=e6<=13` 和 `U6=e6%10`, the new hypothesis gives `e6=9`.
The actual carry recurrences imply

```
low_e(7)=0,
back_e(7)=1.
```

The previous growth formula is

```
9 = e6 = (a6+1)%10 + 4 + back_a(6),
back_a(6) = (a6+back_a(7))/10.
```

It permits `a6=4` or `a6=13`. The `f -> a` equation already gives
`a6>=6` when `f5=6`, or `a6>=5` when `f5=15`. Thus

```
a6=13,
low_a(7)=1,
back_a(6)=1.
```

For `f5=6`, the exact equation for this coefficient is

```
13 = f6%10 + 6 + back_f(6).
```

For `f5=15`, it is

```
13 = (f6+1)%10 + 5 + back_f(6).
```

In either case, using `back_f(6)=(f6+back_f(7))/10`, the complete
coefficient consequence is

```
f6 in {7,16},
f6=7  -> low_f(7)=0 and back_f(6)=0,
f6=16 -> low_f(7)=1 and back_f(6)=1.
```

### Interior validity at index seven

The earlier note establishes `F>=7`. If `F=7`, admissible reflection
identifies `f6=f0=18`, contradicting `f6 in {7,16}`. Hence `F>=8`.
Every index-seven growth formula used below is therefore interior, with
no new public age or width premise.

## Incoming eighth coefficients

The `f -> a` equation at index seven is exactly

```
f6=7  -> a7 = f7%10 + 7 + back_f(7),
f6=16 -> a7 = (f7+1)%10 + 6 + back_f(7).
```

It gives `6<=a7<=17`. The next growth equation is

```
e7 = (a7+1)%10 + 3 + back_a(7),
back_a(7) = (a7+back_a(8))/10.
```

For `6<=a7<=8`, this reduces to `e7=a7+4`.
For `a7=9`, it gives `e7 in {3,4}`.
For `10<=a7<=17`, it reduces to `e7=a7-5`.
Thus `e7<=12`. The known `back_e(7)=1` gives `e7>=9`.

The `e -> U` delayed high digit is again exactly zero:

```
e6 + back_e(7) - 10*back_e(6) = 9+1-10 = 0.
```

Since `low_e(7)=0`, this proves

```
9<=e7<=12,
U7=e7%10,
U7<=2 or U7=9.
```

The resulting exact necessary coefficient table is:

| U7 | e7 | a7 |
| --- | --- | --- |
| 0 | 10 | 6 or 15 |
| 1 | 11 | 7 or 16 |
| 2 | 12 | 8 or 17 |
| 9 | 9 | 14 |

The `f6=7` case additionally excludes `a7=6`; the `f6=16` case excludes
`a7=17`. No existence of a global row is inferred from this table.

In the exceptional `U7=9` case, the two equations for `f -> a` become

```
f6=7  -> 14 = f7%10 + 7 + back_f(7),
f6=16 -> 14 = (f7+1)%10 + 6 + back_f(7).
```

Both force `f7 in {7,16}`. Conversely, either allowed `f7` value makes
`a7=14` in both allowed `f6` cases. Therefore, under the fixed assumptions
of this note, the exceptional coefficient conditions are equivalent:

```
U7=9  <->  e7=9  <->  a7=14  <->  f7 in {7,16}.
```

They also give `low_e(8)=0`, `back_e(8)=1`, `low_a(8)=1`,
`back_a(7)=1`, 和 `back_U(8)=0`.

## Exact effect on Tback7 和 Rback7

The already known `U6=9`, `low_U(6)=1`, 和 `back_U(6)=0` imply

```
low_U(7)=1, back_U(7)=0, T6=9.
```

The frozen SixthCoupling endpoint gives `low_T(6)=0`, hence `low_T(7)=0`.
At index seven the original nongrowth formula is

```
T7 = (U7+1)%10 + (U7+back_U(8))%10.
```

If `U7<=2`, this gives `T7<=6`. Therefore

```
back_T(7) = (T7+back_T(8))/10 = 0.
```

If `U7=9`, the already known `back_U(7)=0` forces `back_U(8)=0`.
Consequently

```
T7=9,
back_T(7)=back_T(8).
```

Thus the precise incoming/outgoing cut relation is

```
back_T(7)=1
  <-> U7=9 and back_T(8)=1
  <-> a7=14 and back_T(8)=1
  <-> f7 in {7,16} and back_T(8)=1.
```

When this bit is one, `T7=9`, `low_T(7)=0`, 和 `back_T(8)=1` give

```
R7 = 9%10 + (9+1)%10 = 9,
back_R(7)=back_R(8).
```

In the other exceptional subcase `U7=9` with `back_T(7)=0`, one has
`back_T(8)=0`, `R7=18`, 和 `back_R(7)=1`.

## Q5 classification under U6=9

Since `T6=9`, the reflected recurrence gives
`back_T(6)=back_T(7)`. If that bit is zero, the original emission at
index six gives `R6=18`, so `back_R(6)=1` 和 `Q5=15`.
This conclusion uses the frozen exact SixthCoupling identity; it needs
no additional palindrome premise within the `U6=9` branch.

If that bit is one, then `R6=9` 和
`back_R(6)=back_R(7)=back_R(8)`. The complete necessary classification is:

| Q5 | Incoming eighth coefficients | Remaining actual reflected cuts |
| --- | --- | --- |
| 15 | Any displayed allowed U7 case | `back_T(7)=0` |
| 16 | `U7=e7=9`, `a7=14`, `f7 in {7,16}` | `back_T(8)=1`, `back_R(8)=0` |
| 17 | `U7=e7=9`, `a7=14`, `f7 in {7,16}` | `back_T(8)=1`, `back_R(8)=1` |

The rows for 16 和 17 are equivalences under the fixed assumptions,
not asserted global realizations. Both exceptional values still require
an additional actual incoming constraint on the inward reflected bits.
This note does not attempt an inward-run induction or exclude either
exceptional case uniformly.

## Preserved premises 和 authority

The incoming histories 和 original 48-pair projection are exactly those
recorded in `EXISTING_PAIR_PROJECTION.json`, bound to genuine d396.
The outgoing public identities are unchanged from SixthCoupling owner
`8ae0a6426ce0e48aad0788a8ca27ae2c5d0971de`. Support has supplied a narrow
two-line proof repair, locally `six_fourteen_sixth_r1`, preserving both
public types 和 the full audit; root owns its review/publication.
Native acceptance of the new composition remains pending.
Every displayed calculation uses the existing physical carry/emission
identities; no inverse table, orbit, or rank data was generated.
