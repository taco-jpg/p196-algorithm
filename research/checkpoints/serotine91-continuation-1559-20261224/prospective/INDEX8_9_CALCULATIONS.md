# Bounded index-eight 和 index-nine continuation

Status: exact algebraic derivation through indices eight 和 nine only.
No new Lean source, inverse/orbit evaluation, native execution, or induction
claim. Both residual Q5 cases remain conditional on the original SAME-row
premises 和 the pending new composition interfaces.

## Fixed residual state

Use the paired-word notation 和 widths from `INDEX7_CALCULATIONS.md`:
three incoming growths `f -> a -> e -> U`, followed by three nongrowths
`U -> T -> R -> Q`. Write `low_q(i)` 和 `back_q(i)` for actual carries.

This calculation concerns the residual alternatives `Q5=16` or `Q5=17`.
The two previous bounded calculations force

```
U6=U7=9,
e6=e7=9,
a6=13, a7=14,
f6 in {7,16}, f7 in {7,16}.
```

Let `s=0` in the Q5=16 case 和 `s=1` in the Q5=17 case. At the
entry to index eight, the actual low/reflected state is

```
low_a(8)=1, back_a(7)=1,
low_e(8)=0, back_e(7)=back_e(8)=1,
low_U(8)=1, back_U(7)=back_U(8)=0,
low_T(8)=0, back_T(7)=back_T(8)=1,
low_R(8)=1, back_R(7)=back_R(8)=s.
```

For the original row f,

```
f7=7  -> low_f(8)=back_f(7)=0,
f7=16 -> low_f(8)=back_f(7)=1.
```

These are consequences of actual carry recurrences, not independently
chosen state bits.

## Room for index eight

The index-seven calculation gives `F>=8`. If `F=8`, reflection gives
`f7=f0=18`, contrary to `f7 in {7,16}`. Therefore `F>=9`, so index
eight is interior in f 和 in every later incoming row.

## Index eight: exact coefficient bounds

The first incoming growth gives

```
f7=7  -> a8 = f8%10 + 7 + back_f(8),
f7=16 -> a8 = (f8+1)%10 + 6 + back_f(8).
```

Hence `6<=a8<=17`. The next growth gives

```
e8 = (a8+1)%10 + 4 + back_a(8),
back_a(8) = (a8+back_a(9))/10.
```

For `6<=a8<=8`, the result is `e8=a8+5<=13`.
For `a8=9`, it is `e8 in {4,5}`.
For `10<=a8<=17`, it is `e8=a8-4<=13`.
The known `back_e(8)=1` also implies `e8>=9`.

The third growth has delayed high digit
`e7+back_e(8)-10*back_e(7)=9+1-10=0`. Consequently

```
9<=e8<=13,
U8=e8%10,
U8<=3 or U8=9.
```

The original nongrowth formula is

```
T8 = (U8+1)%10 + (U8+back_U(9))%10.
```

If `U8<=3`, then `T8<=8`, contradicting
`back_T(8)=(T8+back_T(9))/10=1`. Thus the residual cases force

```
U8=e8=9.
```

Solving the exact equation

```
9 = (a8+1)%10 + 4 + back_a(8)
```

gives `a8=4` or `a8=13`. The lower bound `a8>=6` removes four, so
`a8=13`. The first-growth equations now give

```
f7=7  -> 13 = f8%10 + 7 + back_f(8),
f7=16 -> 13 = (f8+1)%10 + 6 + back_f(8),
```

with `back_f(8)=(f8+back_f(9))/10`. Both yield exactly

```
f8 in {6,15},
f8=6  -> low_f(9)=back_f(8)=0,
f8=15 -> low_f(9)=back_f(8)=1.
```

## Reflected-state transport through index eight

From `U8=9` 和 `back_U(8)=0`, the recurrence forces `back_U(9)=0`.
The outgoing emitted coefficient is `T8=9`. Since `low_T(8)=0`,
one gets `low_T(9)=0`. The known `back_T(8)=1` now forces
`back_T(9)=1`.

The second emitted coefficient is

```
R8 = 9%10 + (9+1)%10 = 9.
```

Thus `low_R(9)=1` 和 `back_R(9)=back_R(8)=s`.
The incoming recurrences give

```
low_a(9)=back_a(8)=1,
low_e(9)=0, back_e(9)=1,
low_U(9)=1.
```

The outgoing pattern therefore survives this step, but the incoming
preceding coefficients have changed from `(f7,a7)=({7,16},14)` to
`(f8,a8)=({6,15},13)`.

## Room for index nine

The previous room bound was `F>=9`. If `F=9`, reflection gives
`f8=f0=18`, contrary to `f8 in {6,15}`. Hence `F>=10`, which
justifies every interior index-nine formula below.

## Index nine: exact coefficient bounds

The first incoming growth is now

```
f8=6  -> a9 = f9%10 + 6 + back_f(9),
f8=15 -> a9 = (f9+1)%10 + 5 + back_f(9).
```

It gives `5<=a9<=16`. The next growth is

```
e9 = (a9+1)%10 + 3 + back_a(9),
back_a(9) = (a9+back_a(10))/10.
```

For `5<=a9<=8`, the result is `e9=a9+4<=12`.
For `a9=9`, it is `e9 in {3,4}`.
For `10<=a9<=16`, it is `e9=a9-5<=11`.
The known `back_e(9)=1` gives the lower bound nine.

Again the third growth has delayed high digit zero, so

```
9<=e9<=12,
U9=e9%10,
U9<=2 or U9=9.
```

If `U9<=2`, then `T9<=6`, contradicting `back_T(9)=1`.
The residual cases therefore force `U9=e9=9`.

## A new incoming split at index nine

The equation

```
9 = (a9+1)%10 + 3 + back_a(9)
```

now gives **two permitted values**, `a9=5` or `a9=14`.
The bound `a9>=5` does not remove five.

### Branch A: a9=14

The two first-growth equations reduce to

```
f8=6  -> 14 = f9%10 + 6 + back_f(9),
f8=15 -> 14 = (f9+1)%10 + 5 + back_f(9).
```

Using the exact reflected recurrence, either equation forces
`f9 in {8,17}`. Conversely, both displayed f9 values produce a9=14
for either allowed f8 value. The resulting carry state is

```
f9=8  -> low_f(10)=back_f(9)=0,
f9=17 -> low_f(10)=back_f(9)=1,
low_a(10)=back_a(9)=1.
```

### Branch B: a9=5

The case `f8=6` is impossible because its growth equation gives a9>=6.
Thus `f8=15`, 和 the exact remaining equation is

```
5 = (f9+1)%10 + 5 + back_f(9).
```

Both nonnegative terms beyond five must vanish. The coefficient bound
`f9<=18` then gives

```
f9=9,
back_f(9)=0,
back_f(10)=0,
low_f(9)=low_f(10)=1.
```

Conversely, `f8=15`, `f9=9`, 和 `back_f(10)=0` give a9=5 by the
same equations. This branch has

```
low_a(10)=0,
back_a(9)=0.
```

Thus the branch condition is the exact equivalence

```
a9=5 <-> f8=15 and f9=9 and back_f(10)=0.
```

This is a conditional local identity, not a claim that a global row
realizes the branch.

## Outgoing cuts at the exit

Both branches still have `e9=U9=9`. Their actual recurrences force

```
low_e(10)=0, back_e(10)=1,
low_U(10)=1, back_U(10)=0,
T9=9, low_T(10)=0, back_T(10)=1,
R9=9, low_R(10)=1, back_R(10)=s.
```

The residual Q5 distinction is therefore still exactly

| Q5 | back_T(10) | back_R(10) |
| --- | --- | --- |
| 16 | 1 | 0 |
| 17 | 1 | 1 |

The incoming exit states are different:

| Branch | f8 | f9 | a9 | low_f(10) | back_f(9) | low_a(10) | back_a(9) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| A1 | 6 or 15 | 8 | 14 | 0 | 0 | 1 | 1 |
| A2 | 6 or 15 | 17 | 14 | 1 | 1 | 1 | 1 |
| B | 15 | 9 | 5 | 1 | 0 | 0 | 0 |

Branch B additionally fixes `back_f(10)=0`. None of the three listed
f9 values equals the outer coefficient f0=18. Thus `F=10` is impossible
by reflection, 和 `F>=11` remains available at the exit.

## What is established 和 what is still needed

The exact room invariant is maintained for these two specified steps:
the preceding room bound plus a forced last coefficient unequal to f0
excludes equality with the next boundary width. No subtraction or
interior-emission premise has been assumed without this check.

The outgoing nine/carry pattern propagates through index nine. The
incoming state does **not** return to the state at index eight:
Branch A has a different f coefficient pair, while Branch B changes
both the a low/reflected carry state 和 the f low/reflected relation.

A repeatable induction would require a state invariant containing every
permitted incoming successor, its carry relations, 和 a valid terminal
boundary argument. Those obligations are not supplied by this bounded
calculation. Neither Q5=16 nor Q5=17 is globally excluded here.
