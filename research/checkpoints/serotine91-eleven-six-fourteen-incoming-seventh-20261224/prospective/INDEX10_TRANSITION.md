# One-column transition from the two retained index-nine states

Status: bounded symbolic calculation at index ten. No new Lean source,
trajectory/inverse evaluation, state census, or blanket induction claim.
The index-seven assessment has independent arithmetic PASS; this further
calculation is preserved for subsequent review.

## Entry state

Use the SAME paired words `f,a,e,U,T,R,Q` 和 widths from the previous notes.
The first three transitions grow; the next three do not grow.
Write `low_q(i)` 和 `back_q(i)` for actual carries.

The residual Q5 alternatives are sixteen 和 seventeen. Put `s=0` or `s=1`
respectively. The exact index-nine output state is

```
e9=U9=T9=R9=9,
low_e(10)=0, back_e(10)=1,
low_U(10)=1, back_U(10)=0,
low_T(10)=0, back_T(10)=1,
low_R(10)=1, back_R(10)=s.
```

There are two incoming branches:

```
A: a9=14, f9 in {8,17},
   low_a(10)=back_a(9)=1,
   f9=8  -> low_f(10)=back_f(9)=0,
   f9=17 -> low_f(10)=back_f(9)=1.

B: a9=5, f8=15, f9=9,
   low_a(10)=back_a(9)=0,
   low_f(10)=1, back_f(9)=back_f(10)=0.
```

The previous note gives `F>=11`, so index ten is interior in every row.

## Incoming branch A

The first growth equation is

```
f9=8  -> a10 = f10%10 + 8 + back_f(10),
f9=17 -> a10 = (f10+1)%10 + 7 + back_f(10).
```

Thus `7<=a10<=18`; the f9=17 branch has the sharper upper bound seventeen.
The next growth gives

```
e10 = (a10+1)%10 + 4 + back_a(10),
back_a(10)=(a10+back_a(11))/10.
```

The splits a10<=8, a10=9, 和 a10>=10 give e10<=14.
The known back_e(10)=1 gives e10>=9. The third growth again has delayed
high digit zero, hence U10=e10%10. Therefore U10<=4 or U10=9.

If U10<=3, the original nongrowth formula gives T10<=8, contradicting
back_T(10)=1. Branch A therefore permits exactly the following necessary
coefficient alternatives:

```
A9: U10=e10=9, a10=13, f10 in {5,14}.

A4: U10=4, e10=14, a10=18,
    f9=8, f10=9, back_f(10)=back_f(11)=1.
```

For A9, the a10=13 first-growth equations are

```
13=f10%10+8+back_f(10), or
13=(f10+1)%10+7+back_f(10),
```

which both give f10=5 or14. For A4, a10=18 excludes f9=17; the other
equation forces the remainder nine 和 back_f(10)=1, hence f10=9 和
back_f(11)=1.

The A4 branch also has low_f(11)=0. Apply the accepted public
`opposed_nines_force_zero_next_carry` to the SAME f->a growth at i=11:
the previous coefficient is f10=9, low_f(11)=0, 和 back_f(10)=1.
This gives the additional actual cross-row cut

```
A4 -> back_a(11)=0.
```

## Incoming branch B

Because back_f(10)=0, the reflected recurrence gives f10<=9.
The first growth equation is

```
a10=(f10+1)%10+9.
```

For f10<=8, this is a10=f10+10. For f10=9, it is a10=9, 和 the
known zero reflected cut forces back_f(11)=0.
The next growth equation is

```
e10=a10%10+5+back_a(10).
```

For a10>=10, back_a(10)=1 和 e10=a10-4. For a10=9, it is
e10=14+back_a(10), with back_a(10)=back_a(11).
Together with back_e(10)=1, these equations give 9<=e10<=15.
Again U10=e10%10, 和 the known T reflected carry removes U10<=3.
The complete necessary coefficient alternatives for B are

```
B9:  U10=e10=9, a10=13, f10=3.

B4a: U10=4, e10=14, a10=18, f10=8.

B4b: U10=4, e10=14, a10=f10=9,
     back_f(11)=0, back_a(10)=back_a(11)=0.

B5:  U10=5, e10=15, a10=f10=9,
     back_f(11)=0, back_a(10)=back_a(11)=1.
```

In B5, low_a(11)=0. Applying the same accepted opposed-nines theorem
to the SAME a->e growth at i=11 gives

```
B5 -> back_e(11)=0.
```

No hypothesis about a new inverse, a replacement row, or a later
trajectory is used for either opposed-nines application.

## Complete incoming exit correlations

Every row below is a conditional local consequence, not a global
existence assertion. An unlisted inward bit remains the actual carry;
its global realizability is not asserted to be unconstrained.

| Branch | f9 | f10 | a10 | e10 | U10 | low_f(11) | back_f(10) | low_a(11) | back_a(10) | Additional cut |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| A9a | 8 or17 | 5 | 13 | 9 | 9 | 0 | 0 | 1 | 1 | none derived |
| A9b | 8 or17 | 14 | 13 | 9 | 9 | 1 | 1 | 1 | 1 | none derived |
| A4 | 8 | 9 | 18 | 14 | 4 | 0 | 1 | 1 | 1 | back_f(11)=1, back_a(11)=0 |
| B9 | 9 | 3 | 13 | 9 | 9 | 0 | 0 | 1 | 1 | none derived |
| B4a | 9 | 8 | 18 | 14 | 4 | 0 | 0 | 1 | 1 | none derived |
| B4b | 9 | 9 | 9 | 14 | 4 | 1 | 0 | 0 | 0 | back_f(11)=back_a(11)=0 |
| B5 | 9 | 9 | 9 | 15 | 5 | 1 | 0 | 0 | 1 | back_f(11)=0, back_a(11)=1, back_e(11)=0 |

For e10=9, low_e(11)=0 和 back_e(11)=1. For e10=14 or15,
low_e(11)=1; the B5 zero cut is the additional restriction stated above.

## Outgoing classification at the same column

Put eta=back_U(11), theta=back_T(11), phi=back_R(11).
Each is an actual bit. At entry the three low carries are respectively
one, zero, 和 one.

### U10=9

The known back_U(10)=0 forces eta=0. Then

```
T10=9, theta=1,
R10=9, phi=s,
low_U(11)=1, low_T(11)=0, low_R(11)=1.
```

### U10=4

The exact emissions give

```
T10=9+eta,
eta+theta>=1.
```

If eta=0, theta=1 is required, 和

```
T10=R10=9, phi=s,
low_U(11)=0, low_T(11)=0, low_R(11)=1.
```

If eta=1, then

```
T10=10, R10=theta,
s=(R10+phi)/10=0,
low_U(11)=0, low_T(11)=1, low_R(11)=0.
```

Thus Q5=17 with U10=4 requires exactly
`(eta,theta,phi)=(0,1,1)`. Q5=16 admits the eta=0 branch with phi=0,
or eta=1 with theta 和 phi still actual bits.

### U10=5

This coefficient occurs only in incoming branch B5. The exact emissions
are

```
T10=11+eta,
R10=2+2*eta+theta<=5,
s=(R10+phi)/10=0,
low_U(11)=0, low_T(11)=1, low_R(11)=0.
```

Therefore this branch requires Q5=16. The original reflected cut of T
at ten is one for either theta value. No relation phi=s is retained.

### Outgoing table

| U10 | eta | theta | T10 | R10 | Required Q5 | phi |
| --- | --- | --- | --- | --- | --- | --- |
| 9 | 0 | 1 | 9 | 9 | 16 or17 | Q5-16 |
| 4 | 0 | 1 | 9 | 9 | 16 or17 | Q5-16 |
| 4 | 1 | 0 or1 | 10 | theta | 16 | actual bit |
| 5 | 0 or1 | 0 or1 | 11+eta | 2+2*eta+theta | 16 | actual bit |

The last two rows show why the previous nine-state carry invariant does
not propagate unchanged: Q5 remains sixteen, but back_T(11) may now be
zero 和 back_R(11) need not equal the old label s.

## Room at the exit

Every displayed f10 value belongs to {3,5,8,9,14}; none equals f0=18.
If F=11, reflection would identify f10=f0. Hence F>=12 at the exit.
The two opposed-nines applications already require only i=11<=F,
which was supplied by the entry room bound F>=11.

## Finite symbolic description, without a census

A uniform local state can store the three previous coefficients

```
p_f=f(i-1), p_a=a(i-1), p_e=e(i-1),
```

plus the six current forward bits low_q(i) 和 six reflected bits
back_q(i), for q in {f,a,e,U,T,R}. The fixed width offsets 和 the
three growth/three nongrowth flags are retained as parameters.
The historical Q5 label is kept separately; it is not overwritten
with a later reflected bit after an escaping branch.

For one interior step, write x_q=q(i) 和 b'_q=back_q(i+1).
The complete local algebraic relation is

```
back_q(i) = (x_q+b'_q)/10,
low_q(i+1) = (x_q+low_q(i))/10,
0<=x_q<=18, b'_q<=1,

x_a = (x_f+low_f(i))%10 + (p_f+back_f(i))%10,
x_e = (x_a+low_a(i))%10 + (p_a+back_a(i))%10,
x_U = (x_e+low_e(i))%10 + (p_e+back_e(i))%10,

x_T = (x_U+low_U(i))%10 + (x_U+b'_U)%10,
x_R = (x_T+low_T(i))%10 + (x_T+b'_T)%10.
```

The existing opposed-nines theorem adds, for each growing pair q->q',
the finite state implication

```
p_q=9 and low_q(i)=0 and back_q(i)=1 -> back_q'(i)=0.
```

The previous reflected bit is one in that situation by the exact
recurrence for p_q=9. Thus the implication matches the public theorem's
hypotheses rather than assuming a separate free cut.

All scalar fields in this local representation have finite ranges.
This establishes a finite symbolic transition description; it does
not identify a closed reachable subset, enumerate states, or assert
that locally permitted states have global canonical realizations.
A continued proof still needs closure under every listed branch,
the actual symmetry/room invariant, 和 a terminal argument. None is
claimed from this one-column calculation.
