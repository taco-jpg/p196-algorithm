# Modified U4/Q9 exit: following-column and center classification

Status: prospective symbolic derivation from the retained physical interfaces. No new Lean source, native execution, inverse query, orbit query, assignment enumeration, global realization, or exclusion is claimed. All other modified-run exit arms remain.

## Exact parent and scope

Generic parent: `ElevenSixFourteenSwappedRNineRun`, source 51722 / b152915a56d9e3a3963c3b0df4547edf98c01955965d82bb2538b5981dd16446, packet dbd24bf362de0f3a33443e4ab8bbd1a3d4d37aa3; complete owner bc04edfb8ee8017a204a0261868aa49416c92206. Its full3 independent review is f1b256cec5cccd3e68c1e92d774cee9341adde21, PASS258+32.

The retained rows are folded coefficient functions f,a,e,u, with SAME growths F→A→E→U, A=F+1, E=A+1, L=E+1. U→T→R→Q are the three actual NG transitions; Q→S grows, then S→Z→W are NG, with actual W-small. The generic interface retains no producer of F.

Let i be the final modified frame, v=i+1 its first U4/U5 exit, and j=v+1. This note takes only the conclusion-side U_v=4, Q_v=9 branch. The retained SwappedRPoint supplies the entire FourIncomingProfile and ordinary Q ports/profile at v.

The old odd-center alternative has Q_v=1. Therefore Q_v=9 makes v<A/2, hence j<=A/2. This derives the room; no new actual-orbit premise is inserted. At j, ordinary Q ports/profile follow from accepted OrdinaryNinePrefixR1 at v with offset1. Its new nine-interval premise is just Q_v=9.

Notation: X-low(h)=carry X h; X-back(h)=carry X(width(X)-h). Every bit below denotes an actual carry of the displayed SAME row.

## Inherited entry state at j

The U4/Q9 parent tuple is (U,T,R,Q)_v=(4,9,9,9). At j it supplies:

```text
(U-low,T-low,R-low)_j = (0,0,1)
(U-back,T-back,R-back)_j = (0,1,0)
E_v=14, E-low(j)=1, E-back(v)=1.
```

Set x=U_j, t=T_j, r=R_j, q=Q_j and
eta=U-back(j+1), theta=T-back(j+1), phi=R-back(j+1).
Their bounds eta,theta,phi<=1 come from actual admissibility.

The actual reflected recurrences and NG equations are:

```text
0 = (x+eta)/10
1 = (t+theta)/10
0 = (r+phi)/10
t = x%10 + (x+eta)%10
r = t%10 + (t+theta)%10
q = (r+1)%10 + (r+phi)%10.
```

E→U growth at j gives
x=(E_j+1)%10+4+E-back(j), so x>=4.
The first reflected equation gives x<=9.
The SAME ordinary Q profile gives q in {0,1,2,4,9}.

## Six necessary following tuples

Tuple columns are literal correlated values, not independently selectable bits.

| Row | U_j | T_j | R_j | Q_j | eta | theta | phi | U-low(j+1) | T-low(j+1) | R-low(j+1) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 9 | 9 | 9 | 1 | 1 | 0 | 0 | 0 | 1 |
| 2 | 5 | 10 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| 3 | 5 | 10 | 0 | 2 | 0 | 0 | 1 | 0 | 1 | 0 |
| 4 | 5 | 10 | 1 | 4 | 0 | 1 | 1 | 0 | 1 | 0 |
| 5 | 6 | 12 | 4 | 9 | 0 | 0 | 0 | 0 | 1 | 0 |
| 6 | 7 | 14 | 9 | 9 | 0 | 1 | 0 | 0 | 1 | 1 |

Derivation without bit enumeration:
1. U-back(j)=0 gives t=2x+eta.
2. T-back(j)=1 gives t+theta>=10. For t=9, theta=1 and r=9. For t>=10, r=2t+theta-20.
3. R-back(j)=0 gives r+phi<=9. If r=9, phi=0 and q=9. If r<=8, q=2r+1+phi. The five-value Q cover therefore restricts r to0,1,4,9, with the displayed phi.
4. Solving r=2t+theta-20 gives t10,12,14, besides the t9 boundary. Then t=2x+eta gives exactly the six displayed tuples.
5. The next low cuts are the actual low recurrences: x/10, t/10, (r+1)/10.

## Retained E alternatives

From x=(p+1)%10+4+b, b=(p+nextEBack)/10, p=E_j<=18:

| U_j | Necessary (E_j,E-back(j)) | Additional actual E cuts |
|---:|---|---|
| 4 | (9,0) | E-back(j+1)=0; E-low(j+1)=1 |
| 5 | (0,0) or (9,1) | low(j+1)=0 or1 respectively; upper9 case has back(j+1)=1 |
| 6 | (1,0) or (10,1) | low(j+1)=0 or1 respectively |
| 7 | (2,0) or (11,1) | low(j+1)=0 or1 respectively |

All original phase4/phase5 A alternatives remain attached; these E pairs are not free row replacements.

## Potential center j=A/2: even A is impossible

For A=2j, L=2j+2. Each reflected bit at j+1 equals the corresponding low bit at j+1. Every listed row violates that equality:
row1 at U; rows2,3,5 at T; rows4,6 at R.
This is an actual index collision, requiring no choice of a new inward carry.

## Potential center j=A/2: odd A leaves only row2

For A=2j+1, E=2j+2 and L=2j+3. The two central E coefficients are equal p=E_j=E_(j+1), so, with E-low(j)=1,

```text
c=E-low(j+1)=(p+1)/10
E-back(j)=(p+c)/10
U_(j+1)=2*((p+c)%10).
```

- Row1 requires p9 and E-back(j)=0. Its actual central recurrence instead gives c1 and E-back(j)=1.
- Rows2/3/4 give U-center0, T-center0, R-center2, Q-center4. Actual T-back(j+1)=0 removes row4; actual R-back(j+1)=0 removes row3.
- Row5 gives U-center2, T-center4, R-center10. Its actual R-low center0 forces R-back(j+1)=1, contradicting phi0.
- Row6 gives U-center4, T-center8; its actual T-low center1 forces T-back(j+1)=0, contradicting theta1.

Thus the only remaining necessary odd-center tuple is:

```text
(U,T,R,Q)_j = (5,10,0,1)
next lows = (0,1,0), next backs = (0,0,0)
(U,T,R,Q)_(j+1) = (0,0,2,4)
E_j=E_(j+1) in {0,9}.
```

Accepted OrdinaryExitCenter permits this alignment: Q_j=1 requires 2j+3<=L, while the odd-center width is exactly L=2j+3. It gives no contradiction here.

## SAME A classification at the remaining odd center

Retain all three original FourIncomingProfile phase aliases. Growth A→E and actual A-center parity give:

| Original phase at i | A_v | A-low(j) | A-back(v) | Necessary A_j | A-back(j) | E_j |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 9 | 0 | 1 | 10 | 1 | 0 |
| 5 | 9 | 0 | 0 | 0 | 0 | 9 |
| 5 | 18 | 1 | 1 | 0 | 0 | 9 |

These follow from the exact growth equation at j and the central carry equality A-back(j)=A-low(j+1). In particular the phase5 A_v18 row is not silently discarded at this stage.

## SAME F excludes only the phase5 A_v18 center alias

Now F=A-1=2j. Define actual symmetric cells and cuts:

```text
m=f_(j-1)=f_j, y=f_(j-2)=f_(j+1)
ell=F-low(j-1), c=F-low(j), b=F-low(j+1), gamma=F-low(j+2)
c=(m+ell)/10
b=(m+c)/10
gamma=(y+b)/10
A_j=2*((m+c)%10)
A_v+10*gamma=(m+ell)%10+y+b.
```

The preceding low recurrence also retains ell=(y+delta)/10 for the actual bit delta=F-low(j-2)<=1.

A_j0 gives either (m,c,b)=(0,0,0) or (9,1,1), with ell1 in the latter.
- With A_v18 and m0, the equation would read 18+10*(y/10)=ell+y, impossible since ell<=1 and y%10<=9.
- With A_v18 and m9, it would read 18+10*((y+1)/10)=y+1, impossible by the remainder bound.

This removes the phase5 A_v18 alias only at this new odd center. No earlier producer of F is needed. It does not remove the earlier retained odd-center Q1 alternative at v.

For the two surviving aliases, the exact necessary F families are:

| Phase | A_v | A_j | m | y | ell | c | b |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 9 | 10 | 5 | 4 | 0 | 0 | 0 |
| 4 | 9 | 10 | 5 | 13 | 1 | 0 | 0 |
| 4 | 9 | 10 | 14 | 4 | 0 | 1 | 1 |
| 4 | 9 | 10 | 14 | 13 | 1 | 1 | 1 |
| 5 | 9 | 0 | 0 | 9 | 0 | 0 | 0 |
| 5 | 9 | 0 | 0 | 18 | 1 | 0 | 0 |
| 5 | 9 | 0 | 9 | 18 | 1 | 1 | 1 |

The fifth row additionally forces delta0. The other rows retain the actual delta and its recurrence; this table is a necessary-family statement, not a realization claim.

## Proposed next source obligation

A full SAME-row following-point theorem under the retained modified U4/Q9 branch can return:
- the entire old point and selected first-exit witness;
- all six following tuples and correlated E alternatives;
- j<A/2, or the precise odd-center row2 family with the seven SAME F profiles above.

The existing U4/Q2/Q4 alternatives, old terminal Q1 family at v, modified U5/Q2/Q4 alternatives, and conditional original-phase4 return remain unchanged. This note does not claim a universal new center gap.
