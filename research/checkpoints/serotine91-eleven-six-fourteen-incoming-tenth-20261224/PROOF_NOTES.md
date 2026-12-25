# IncomingTenth: the lower-five corridor is retained

Status: source-only, pending independent source review and the parent/native
acceptances. The direct parent is the complete locally root-reviewed
IncomingNinth source. Its immutable archive locator is still pending at author
time; this is recorded explicitly rather than inventing an owner commit.

The SAME supplied rows are `f/F -> a/A -> e/E -> u` under three growths,
with `A=F+1`, `E=A+1`. The only new public hypothesis is `u8=9`.
The entire prior conclusion, including prior `u6=u7=9`, is retained.

## Exact index-eight ancestors

The parent supplies `8<F`, `a7=14`, `f7 in {7,16}`,
`low_a(8)=back_a(7)=1`, `low_e(8)=0`, `back_e(8)=1`,
`6<=a8<=17`, `9<=e8<=13`, and `u8=e8%10`.
The new equality gives `e8=9`. Actual carry recurrence then gives
`low_e(9)=0` and `back_e(9)=1`.

The second growth at index eight gives

```
9+10 = output_a(8)+14+back_a(8),
output_a(8)+10*low_a(9)=a8+1,
back_a(8)=(a8+back_a(9))/10.
```

Explicit cases `a8<=8`, `a8=9`, and `a8>=10` leave exactly
`a8=13`, `low_a(9)=1`, `back_a(8)=1`. The parent lower bound six
excludes the small alternative; no extra coefficient bound is assumed.

For both parent cases `f7=7` and `f7=16`, the first growth gives

```
f8+back_f(8)=6+10*low_f(9).
```

Together with the actual reflected recurrence, this forces `f8=6` or
`f8=15`. If `F=9`, reflection would give `f8=f0=18`, impossible in
both cases. Hence `9<F` before any index-nine interior formula is used.

## Exact next corridor

The first growth at index nine reads

```
f8=6:  a9=output_f(9)+6+back_f(9),
f8=15: a9=output_f(9)+5+back_f(9).
```

Therefore the correct combined interval is `5<=a9<=16`. In particular,
the second case can reach five; this source does not replace its lower bound
with six or remove that branch.

The second growth gives

```
e9=output_a(9)+3+back_a(9),
output_a(9)+10*low_a(10)=a9+1,
back_a(9)=(a9+back_a(10))/10.
```

If `a9<=8`, then `e9=a9+4<=12`. If `a9=9`, the output is zero.
If `a9>=10`, then `e9=a9-5<=11`. The actual cut `back_e(9)=1`
also forces `e9>=9`. The third growth has delayed high term
`e8+back_e(9)-10*back_e(8)=9+1-10=0`, so with `low_e(9)=0`:

```
9<=e9<=12,
u9=e9%10,
u9<=2 or u9=9.
```

No outgoing cut or palindrome hypothesis is used to force the nine alternative.
If a later statement assumes `u9=9`, solving the second-growth equation permits
`a9=5` as well as `a9=14`; the present source leaves both possibilities intact.
This observation is not a claim that either local state occurs in a full orbit.

## Full public contract

The physical and canonical endpoints retain the whole IncomingNinth conclusion
as the first conjunct and append fourteen facts. The supplied actual rows stay
at `t-3,t-2,t-1,t`. The canonical transport is copied byte-for-byte from the
parent, including the accepted ThirdGrowth call and the qualified width API
that derives time-subtraction room internally.

The current-only wrapper constructs the three canonical predecessor rows and
uses the retained `L=F+3` to derive `L>=13`. Its conclusion is this width bound
and `U9<=2 or U9=9`. There is no new actual age, future clock, palindrome,
first-hit, or extra actual width premise. No census, inverse query, orbit
evaluation, periodic-state invariant or global induction is involved.

All three fully expanded audit types are regenerated from the source. Static
author checks do not constitute independent review or native acceptance.
