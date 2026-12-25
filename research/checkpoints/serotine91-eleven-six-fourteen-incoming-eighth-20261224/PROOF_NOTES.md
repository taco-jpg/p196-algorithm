# IncomingEighth: author proof notes

Status: source-only. These notes explain the authored proof; they are not an
independent review or a native Lean result. The sole direct import is the frozen
IncomingSeventh source at `f9b937980168491933be13ba9127deeffc5c5be5`.

## Exact scope

The public physical endpoint retains the complete fifteen-clause parent result.
The SAME actual endpoint retains the complete sixteen-clause parent result.
Both append fourteen incoming facts. The new actual premise is only current
coefficient6 equal to nine. The physical statement explicitly names `f0=18`;
the actual statements obtain it from the genuine ThirdGrowth result on the SAME
supplied rows. No outgoing T/R/Q cut assertion is included.

## Fixed coefficients and actual carries

Write `low_q(i)=carry q i` and `back_q(i)=carry q(width(q)-i)`. All these are
actual recursively calculated carries; every bound comes from `carry_bounded`.

The parent gives `9<=e6<=13` and `U6=e6%10`. Thus `U6=9` gives `e6=9`.
The low recurrence gives `low_e(7)=0`, and
`back_e(6)=(e6+back_e(7))/10=1` gives `back_e(7)=1`.

The growth identity at coefficient6 for the first edge gives `a6>=5`, by
separating the two existing `f5=6` and `f5=15` alternatives. The second edge,
with `a5=14` and `back_a(5)=1`, gives

```
output(a,6)+back_a(6)=5.
output(a,6)+10*low_a(7)=a6+1.
back_a(6)=(a6+back_a(7))/10.
```

For `a6<=8`, the reflected carry is zero and the equations force `a6=4`,
contradicting the first-edge lower bound. For `a6=9`, the output digit is zero,
contradicting the first equation. For `10<=a6<=16`, the reflected carry is one
and the low carry is one, giving `a6=13`.

Substituting into the first growth identity and the physical column equation
gives one exact balance for both existing `f5` cases:

```
f6+back_f(6)=7+10*low_f(7).
back_f(6)=(f6+back_f(7))/10.
```

Splitting the actual binary `low_f(7)` gives respectively `f6=7` and `f6=16`.
The parent already gives `F>=7`. At `F=7`, reflection identifies `f6=f0=18`,
contradicting both alternatives. Hence `F>=8`. Every subsequent coefficient7
growth formula is therefore interior; no additional room hypothesis is assumed.

## The eighth coefficient

The first growth at coefficient7 and the two `f6` alternatives give
`6<=a7<=17`. The second edge gives

```
e7=output(a,7)+3+back_a(7),
output(a,7)+10*low_a(8)=a7+1,
back_a(7)=(a7+back_a(8))/10.
```

The three scalar intervals `a7<=8`, `a7=9`, and `a7>=10` yield `e7<=12`.
The actual recurrence `back_e(7)=(e7+back_e(8))/10=1` gives `e7>=9`.
The final growth has delayed reflected contribution `9+1-10=0` and low carry
zero, so `U7=output(e,7)=e7%10`. Therefore `U7<=2` or `U7=9`.

## SAME actual transport

The supplied canonical `f,a,e,d` rows remain fixed at times `t-3,t-2,t-1,t`.
The genuine ThirdGrowth API gives their three growths, exact widths, and `f0=18`.
Its width bound and the original `numeric196_width_bounds` give `t>=3`
internally. The three exact `step` identities therefore use the intended
natural-number times. The copied `next_agrees` helper gives bounded equality
of the physical successors and the SAME canonical successor columns. No new
predecessor is selected inside the SAME-row theorem.

The current-only wrapper constructs canonical witnesses solely to invoke this
SAME-row theorem. It combines `L=F+3` and `F>=8` to conclude `L>=11`, retaining
the same current coefficient7 disjunction. Its hypotheses are the parent
current hypotheses plus `columnSum d L 6=9`, without age, future or palindrome.

## Validation boundary

`static_check.py` verifies exact parent type preservation, all copied helper
bytes, the new argument lists, complete full3 audit regeneration, declared
dependency status and forbidden-placeholder absence. It performs no carry-state
evaluation or proof execution. The source and its parent remain pending original
native acceptance. Root retains publication and activation ownership.
