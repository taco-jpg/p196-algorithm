# Modified-U4/Q9: the following column

This source extends the exact generic modified-R first-exit theorem. Its public premises are byte-identical to that theorem's premises. The conclusion retains the same existential `r`, its bound, the selected frame, the U4/U5 exit, every preceding U9 column, every existing point profile, 和 the original interior-or-odd-terminal alternative. The only appended assertion is conditional on the selected exit having U=4 和 Q=9.

The classification is necessary. It does not assert that any listed family extends to a complete admissible word or to the orbit of 196. It supplies no producer of the F row. The surviving odd-center family remains an explicit conclusion.

## Coordinates 和 inherited data

At the selected frame, write `v=i+1` for its first exit 和 `j=v+1` for the following column. The actual SAME rows satisfy F→A→E→U growth, U→T→R→Q nongrowth, Q→S growth, then S→Z→W nongrowth with the existing W-small premise. The width equalities are A=F+1, E=A+1, L=E+1.

The retained old terminal at v has Q_v=1. Inside the appended Q_v=9 implication this yields v<A/2, hence j≤A/2. No new public room assumption is inserted. The inherited modified U4/Q9 row supplies low U/T/R cuts `(0,0,1)` 和 reflected U/T/R cuts `(0,1,0)` at j, together with E_v=14, E-low(j)=1, E-back(v)=1. The full original `FourIncomingProfile` is retained, including all three A alternatives.

The accepted ordinary-prefix theorem is used at Q_v with offset one. Its finite-nine premise is precisely Q_v=9. Both the full ordinary ports 和 the full ordinary step profile at j are returned.

## Six correlated outgoing rows

Let x=U_j, t=T_j, r=R_j, q=Q_j. Let eta, theta, phi be the actual reflected U/T/R cuts at j+1. Admissibility bounds them by one. The exact equations are

```text
0=(x+eta)/10, 1=(t+theta)/10, 0=(r+phi)/10;
t=x%10+(x+eta)%10;
r=t%10+(t+theta)%10;
q=(r+1)%10+(r+phi)%10.
```

SAME E growth gives x=(E_j+1)%10+4+E-back(j), hence x≥4. The first reflected recurrence gives x≤9, so t=2x+eta. The ordinary Q profile gives q∈{0,1,2,4,9}.

For t=9 the T-back equation forces theta=1, then r=9 和 phi=0. For t≥10, the second emission is r+20=2t+theta. If r=9, phi=0 和 q=9. Otherwise r≤8, so q=2r+1+phi. Solving the five existing Q alternatives yields the following six correlated rows. The proof uses these algebraic cases; it does not search assignments.

| U | T | R | Q | eta | theta | phi | next U-low | next T-low | next R-low |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 9 | 9 | 9 | 1 | 1 | 0 | 0 | 0 | 1 |
| 5 | 10 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| 5 | 10 | 0 | 2 | 0 | 0 | 1 | 0 | 1 | 0 |
| 5 | 10 | 1 | 4 | 0 | 1 | 1 | 0 | 1 | 0 |
| 6 | 12 | 4 | 9 | 0 | 0 | 0 | 0 | 1 | 0 |
| 7 | 14 | 9 | 9 | 0 | 1 | 0 | 0 | 1 | 1 |

The low-cut columns are actual forward recurrences, rather than independent choices. `FourNineFollowingTuples` states every listed coordinate 和 cut.

## SAME E alternatives

For p=E_j, b=E-back(j), c=E-back(j+1), ell=E-low(j+1), the source keeps

```text
x=(p+1)%10+4+b;
b=(p+c)/10;
ell=(p+1)/10;
c≤1.
```

Splitting p≤8 versus p≥9 gives the following necessary pairs. These equations remain in the endpoint, not just their projections.

| U_j | (E_j,E-back(j)) | Additional cuts |
|---:|---|---|
| 4 | (9,0) | E-back(j+1)=0, E-low(j+1)=1 |
| 5 | (0,0) or (9,1) | next low 0 or 1; the latter has next back 1 |
| 6 | (1,0) or (10,1) | next low 0 or 1 |
| 7 | (2,0) or (11,1) | next low 0 or 1 |

## Center analysis

If j=A/2 和 A is even, then L=2j+2. Each next reflected cut equals its corresponding next low cut by literal index equality. The six rows contradict this at U, T, T, R, T, R respectively.

If A=2j+1, then E=2j+2 和 L=2j+3. E_j=E_(j+1) follows from admissibility. Its actual central recurrence gives E-back(j)=(E_j+E-low(j+1))/10. The accepted even-growth center formula computes U_(j+1); the three accepted odd nongrowth center formulas compute T, R, Q there.

The U4 row contradicts the central E cut. The Q2 row contradicts its R reflected cut; the Q4 row contradicts its T reflected cut. The U6 row has R-center10, contradicting its R reflected zero. The U7 row has T-center8, contradicting its T reflected one. The remaining row is retained:

```text
(U,T,R,Q)_j=(5,10,0,1);
next lows=(0,1,0), next reflected cuts=(0,0,0);
(U,T,R,Q)_(j+1)=(0,0,2,4);
E_j=E_(j+1), E_j∈{0,9}.
```

No blanket center gap is asserted.

## SAME A phase aliases

The full original A alternatives are specialized only at this residual odd center. The actual growth equation, the actual low recurrence, 和 the central even-coefficient condition from `Admissible A a` give:

| Phase | A_v | A_j | A-low(j) | A-back(j) | E_j |
|---:|---:|---:|---:|---:|---:|
| 4 | 9 | 10 | 0 | 1 | 0 |
| 5 | 9 | 0 | 0 | 0 | 9 |
| 5 | 18 | 0 | 1 | 0 | 9 |

The A_v=18 alias is still present at this intermediate step. Its later removal uses the retained SAME F row, not an extra predecessor assumption.

## Seven necessary SAME F center families

At F=2j, write m=f_(j−1)=f_j, y=f_(j−2)=f_(j+1), ell=carry f(j−1), c=carry f j, b=carry f(j+1), gamma=carry f(j+2), delta=carry f(j−2). The existing `hi0` gives j≥3, so all these indices are justified internally. The source retains all exact equations:

```text
delta≤1;
ell=(y+delta)/10;
c=(m+ell)/10;
b=(m+c)/10;
gamma=(y+b)/10;
A_j=2*((m+c)%10);
A_v+10*gamma=(m+ell)%10+y+b.
```

A_j=0 forces either (m,c,b)=(0,0,0), or (m,ell,c,b)=(9,1,1,1). In the A_v=18 alias, the growth equation becomes 18+10*(y/10)=ell+y or 18+10*((y+1)/10)=y+1. Each contradicts the decimal remainder bound. This exclusion is confined to the new residual center. The old Q_v=1 terminal remains literally in the public conclusion.

For the surviving A_v=9 alternatives, the exact families are:

| Phase | A_j | m | y | ell | c | b | gamma |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 10 | 5 | 4 | 0 | 0 | 0 | 0 |
| 4 | 10 | 5 | 13 | 1 | 0 | 0 | 1 |
| 4 | 10 | 14 | 4 | 0 | 1 | 1 | 0 |
| 4 | 10 | 14 | 13 | 1 | 1 | 1 | 1 |
| 5 | 0 | 0 | 9 | 0 | 0 | 0 | 0 |
| 5 | 0 | 0 | 18 | 1 | 0 | 0 | 1 |
| 5 | 0 | 9 | 18 | 1 | 1 | 1 | 1 |

The fifth row additionally forces the actual delta=0. In all other rows the actual delta remains unselected, governed by its retained bound 和 recurrence. No row is silently replaced by a fresh independent bit.

## Audit, provenance, status

The sole endpoint calls the existing first-exit theorem once 和 appends its new result inside the same existential. It adds no public hypothesis. Two private helpers, `back_equation` 和 `growth_identity`, are copied byte-exact from the pinned parent. Other APIs are the accepted Foundation center/emission/carry facts 和 the accepted ordinary-prefix theorem. The parent source is still marked canonical-pending; its review is not promoted to native acceptance.

The imported audit expands every task-specific Prop abbreviation, including the full retained old point/terminal profiles 和 all five new profiles. It supplies every original binder in order, then prints the endpoint's axioms. Both established audit renderers must reproduce its exact bytes. The Python generator, lexical guard, literal supplied-row checks, source fragments, parent/API bytes, issue505 scope snapshot, 和 exact construction are included in the reproducible packet.

This freeze has zero Lean/compiler/checker invocations, zero accepted dependency rebuilds, zero generated controller executions, 和 zero ref changes. Static checks validate construction 和 bindings; native elaboration, kernel replay, axiom acceptance, 和 independent source review remain pending.
