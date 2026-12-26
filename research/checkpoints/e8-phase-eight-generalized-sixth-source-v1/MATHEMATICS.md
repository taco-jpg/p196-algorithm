# Generalized sixth-cell necessary profile

Status: SOURCE ONLY; UNCOMPILED.

The SAME positive return has width at least6, phase8 fourth-last cell6 or15,
和 independently third-last/second-last cells5 or14. The fifth-last cell z is
supplied by the existing FifthProfile, without a new z1/10 premise.
The sixth-last cell q has the following necessary cover.

| z | q |
|---|---|
| 1 | 9,18 |
| 10 | 18 |
| 2 | 2,3,7,8,9,11,12,16,17,18 |
| 11 | 2,3,7,8,11,12,16,17,18 |
| 3 | 0,1,2,3,4,6,10,11,12,13,15 |
| 12 | 0,1,2,3,4,6,9,10,11,12,13,15 |

These lists are necessary projections. They do not claim that a listed value
occurs in a physical return.

## Actual coordinate map

Write N=8+width 和 j=N-5. A(u,i), L(u,i), H(u,i) are respectively the
complete-row cell, actual forward prefix carry, 和 actual suffix carry at j+i.
q 和 delta are the phase8 cell/carry at j-1. Width6 keeps that coordinate
inside the cap; no bulk cell is silently substituted.

The new endpoint retains d=(q+delta)/10, the actual phase8 update for y,
和 f=(y+g)/10. f is L(9,1), J is L(10,1), l is L(11,2),
和 E is L(13,3). Thus z2/11 implies l=f 和 E+f=1.
The z3/12 class implies f=0, E=0, 和 J=0 implies l=1.

## Late trace

The exact suffix trace is Phase9 [y,v,11,10,6],
Phase10 [U,V,3,1,13], Phase11 [X,B,4,5],
Phase12 [U12,W,9,10], Phase13 [C,10+W,0],
和 Phase14 [2W+E,1].
Here 10<=B<=13, W=2(B-10)+l, C=W+(U12+r)/10+U12%10,
和 E=(C+s)/10. The Phase15 last cell is
T=1+(2W+E+ell)/10+(2W+E)%10, retaining the actual Phase14
incoming carry ell. Dropping this carry would be an invalid generalization
of the earlier W=l special case.

The pending FifthCell cropped_last_profile applies independently of z.
Its actual supplier keeps the crop15 map, raw last output at16,
true reverse inlets16/17, actual odd exit17, 和 terminals16/18.
It gives T in {2,4,6}. For W<=7 this forces
W in {0,1,2} with E=1, or W in {5,6,7} with E=0.

## Small symbolic projections

For z2/11, v=8. If f=0, l=0 forces y in {0,4,5}; if f=1,
the actual carry equation gives 9<=y<=12. These facts imply the displayed
q covers through the actual phase8 predecessor equation.

For z3/12, v=9 和 f=0. A hypothetical y=8 forces U in {17,18},
J=1, X in {7,8}, U12 in [15,18], C in [12,15], hence E=1.
This contradicts the late relation E=0. Therefore y<=9 和 y!=8,
which gives exactly the two displayed q covers.

The old z1/10 branches call the existing ExceptionalSixth scalar theorem.
No old proof is copied or rerun. Root's retained finite experiment is
provenance only; its reproduction code was not run by this author.

## Dependency boundary

All102 complete original622 records are preserved byte-for-byte. The
separately accepted Phase8 source/object receipt remains an external
accepted provider, while ThirdFamily, NineSuffixBridge, FifthCell,
和 ExceptionalSixth remain explicit pending mathematical providers.
The logical closure is107 modules; no portable combined input is fabricated.
