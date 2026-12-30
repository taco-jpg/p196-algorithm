# Necessary three-column compatibility of both oldest modes

Status: SOURCE/API derivation plus exact bounded JavaScript calculation. No Lean execution or new exclusion theorem.

## Scope

Let the SAME physical rows be h -> p -> g -> r -> s.
The first mode is o=0 or o=1. The widths are H, P=H+o, P, P+1, P+1. The existing late actual width bound supplies3<=H; all represented indices are in range.
The original head13 boundary supplies p0=6, carry(p,P)=0,
carry(p,P-1)=1, g0=13, the100 clock, and the complete SourceGuard(g,P).
The oldest mode theorem retains exactly:
- o=0: h0=3, carry(h,H)=0, carry(h,H-1)=0;
- o=1: h0=15, carry(h,H)=1.

Here h_i,p_i,g_i,r_i denote paired columns, not independent decimal digits.
Every carry in the following equations is the carry of its SAME whole row.
The calculation is a necessary projection of the full premise, not a
sufficient characterization of a common full-width completion.

## Four correlated inner boundaries

Write u=carry(h,H-3), v=carry(p,P-3),
w=carry(g,P-3), z=carry(r,P-2). Each is binary.
They are chosen once for the whole projected trace; the guard positions
do not receive separately selected copies.

Set x=h1, y=h2. All coefficients are at most18.
Let a1=o, a2=floor((x+a1)/10),
b2=floor((y+u)/10), b1=floor((x+b2)/10).

For o=0 retain b1=0 and compute
p1=(x+a1)%10+(x+b2)%10,
p2=(y+a2)%10+(y+u)%10.

For o=1 compute
p1=(x+a1)%10+(15+b1)%10,
p2=(y+a2)%10+(x+b2)%10.

These are the exact accepted folded emissions. The additional high inlet
into p is constrained, not freely selected:
d2=floor((p2+v)/10), d1=floor((p1+d2)/10)=1.
The low carries are c1=0, c2=floor(p1/10).

Then
g1=p1%10+(p1+d2)%10,
g2=(p2+c2)%10+(p2+v)%10.
The exterior is exactly g0=13.

The reflected g carries are
e2=floor((g2+w)/10), e1=floor((g1+e2)/10).
Its low carry at1 is1, at2 is floor((g1+1)/10).
Thus the SAME overflow output has r0=4 and
r1=(g1+1)%10+(13+e1)%10,
r2=(g2+floor((g1+1)/10))%10+(g1+e2)%10.

Finally f2=floor((r2+z)/10), f1=floor((r1+f2)/10).
The low r carry at1 is0, at2 is floor(r1/10).
The full SourceGuard implies these three particular instances:
LowGuard(4,0,f1),
LowGuard(r1,0,f2),
LowGuard(r2,floor(r1/10),z).

The accepted sourceCoefficient_eq_next identifies each coefficient with
the SAME actual overflow output. The accepted image_small_iff also
checks that these guards give s0,s1,s2<=9. No AllowedPair replacement
is used for these tests.

All remaining SourceGuard indices, actual middle meeting, full-word
symmetry, numeric residue/history and original no-earlier-hit premises
remain required. No compatibility of the unrepresented interior is asserted.

## Exhaustive finite projection and original table intersection

For each mode, all19*19*2^4=5776 bounded assignments were checked.
No integer seeds were generated or tested. The original FwdW3 tree was
read literally; wordCode and lookupC were reused. No forward or inverse
reachability classifier, fixed point, transition graph or replacement
table was generated.

| Mode | Local correlated rows | Local oldest triples | FwdW3 correlated rows | FwdW3 oldest triples |
|---|---:|---:|---:|---:|
| Nongrowing head3 | 470 | 49 | 298 | 32 |
| Growing head15 | 1175 | 107 | 337 | 35 |

Both intersections are nonempty. These are survivors of this necessary
projection, not actual orbit states or completed SourceGuard witnesses.

## Complete surviving oldest triple groups

| Mode | h0 | h1 | possible h2 in this necessary projection |
|---|---:|---:|---|
| Nongrowing | 3 | 4 | 9 |
| Nongrowing | 3 | 5 | 2, 3, 4 |
| Nongrowing | 3 | 6 | 5, 6, 7, 8, 9, 10, 11, 12, 13 |
| Nongrowing | 3 | 7 | 3, 4, 5, 7, 8, 9 |
| Nongrowing | 3 | 8 | 10, 11, 13, 14, 15 |
| Nongrowing | 3 | 9 | 0, 1, 2, 3, 5, 6, 7, 8 |
| Growing | 15 | 3 | 6 |
| Growing | 15 | 4 | 10, 11, 13, 14 |
| Growing | 15 | 6 | 9, 14, 15, 16, 17 |
| Growing | 15 | 7 | 0, 1, 3, 4, 5, 6, 8, 9, 10 |
| Growing | 15 | 8 | 9, 15, 16, 17 |
| Growing | 15 | 12 | 17, 18 |
| Growing | 15 | 13 | 0, 1, 2, 4, 5, 9, 10, 11, 13, 14 |

The lossless case file records every retained boundary tuple
(x,y,u,v,w,z), not merely these triple projections.

## One abstract correlated trace per mode

These are local equations, not new integer fixtures.

- Nongrowing: oldest[3,4,9], (u,v,w,z)=(1,1,0,1).
- Growing: oldest[15,3,6], (u,v,w,z)=(0,1,0,1).

Both project to p[6,9,9], g[13,9,9], r[4,3,9], s[8,7,9].
All three displayed SourceGuard instances hold and all these prefixes
are in the existing accepted table. Common full-width completion is unproved.

## Conclusion

Neither whole oldest mode has an empty necessary-prefix intersection.
There is therefore no general mode-exclusion theorem to formalize from
this pass. The operative actual196 frontier still retains heads10,11,12,13.
The precise next missing step is a proof about the SAME full interior
and its actual history, or another already accepted invariant that removes
all surviving correlated cases; arbitrary per-position carry witnesses
cannot replace that obligation.

## Existing proof reuse

The exact public bodies and accepted source/object joins are in API.json.
The parent both-mode source is99a7d8e489355be2ef5bdfe209d87ca0b0b600bc,
full13/40 audit82de6961fa99461876fa0fb1dab0e7ad090d8705, complete
b02535d44f19974ea5c7fbfd68565165796d444b. Its native status remains0.
