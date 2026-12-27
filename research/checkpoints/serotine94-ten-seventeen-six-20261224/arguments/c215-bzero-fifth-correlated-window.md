# SAME B0 fifth-column restriction

## Status and interface

This is a new source-only module with one public full23 endpoint,
Direct196Nongrowth.NineNineElevenMiddleNineBZeroFifth.nine_nine_eleven_middle_nine_bzero_fifth.
Its inputs are exactly the existing eight words c,b,a,u,v,w,q,r; their eight widths;
the complete EarlierFive datum; admissibility of c,b,a; and the SAME cb,ba,au
physical maps. No input, clock, fit assumption, branch choice, or predecessor
before c is added.

The result retains the complete NineNineElevenMiddleNineBZeroOldestIncomingData
from contract1cd9baf0. Only under its existing conclusion-side guards q 3 = 9 and
carry v (LV-2) = 0 does it append BZeroFifthPorts. Every nongrowing/growing
oldest-edge alternative remains in the whole retained parent. No occurrence or
whole-branch exclusion is asserted.

## Fit and exact fourth ports

The retained saturated a -> u record gives 9 <= LA and LU=LA+1. The existing
u -> v profile gives LV=LU; the v -> w growing profile gives LW=LV+1; the
nongrowing suffix gives LW=L=N. The older incoming record gives LB=LA,
and the oldest incoming record gives LC>=8. Thus the source and target fits
for every column4 map are derived first:
LC>=8, LB>=9, LA>=9, LU>=10, LV>=10, LW>=11, L>=11, N>=11.

In this B0 branch the existing data supplies:
a3=9, a.low4=0, a.high4=1, and a grows;
u.low4=1, u.high4=0, and u does not grow;
v3=7, v.low4=0, and v grows;
w.low4=0, w.high4=1, and w does not grow;
q.low4=1, q.high4=0, and q does not grow.
The carry v.high4 is NOT fixed by those facts. Both of its values remain in
the new result. All reflected indices are the same word's width minus the
specified column number.

## The fifth-column equations

Write X=u4, V=v4, W=w4, Q=q4,
H=u.high5, B=v.high4, E=v.high5, F=w.high5, G=q.high5.
Each named carry bit is bounded by1 by the accepted carry_bounded API.
The same carry-transition and emission APIs give

0 = floor((X+H)/10),
B = floor((V+E)/10),
1 = floor((W+F)/10),
0 = floor((Q+G)/10),

V = (X+1) mod10 + (X+H) mod10,
W = V mod10 + (7+B) mod10,
Q = W mod10 + (W+F) mod10.

The final retained map also gives
r4 = (Q+1) mod10 + (Q+G) mod10.

The a -> u delayed residue is (a3+a.high4) mod10 = (9+1) mod10 = 0.
Consequently X = a4 mod10, while the same a.high4=1 supplies
1=floor((a4+a.high5)/10).

No first-three incoming classification is redone. These equations come from
the already selected SAME fourth ports, the existing all-column maps, and
the accepted Foundation formulas at the now-fitted column4.

## Middle window and the free carry B

The q backward quotient bounds Q<=9. The w quotient gives W>=9.
If W=9, F=1 and Q=9. Otherwise W>=10, and the digit/bit bounds reduce
the two remainders to the linear identity Q+20=2W+F. Hence W<=14.
Therefore 9<=W<=14.

If B=0, its quotient bounds V<=9, and the emission becomes W=V+7.
It follows that 2<=V<=7.

If B=1, its quotient gives V>=9. The boundary V=9 would give W=17,
which contradicts W<=14. Thus V>=10 and W=V-2, giving 11<=V<=16.

The u quotient bounds X<=9. At X=9 it forces H=0 and V=9, which neither
middle window allows. Hence X<=8 and the u emission becomes
V=2X+1+H. The exact necessary ranges are therefore:

| SAME v.high4 | u fifth | v fifth |
| --- | --- | --- |
| 0 | 0..3 | 2..7 |
| 1 | 5..7 | 11..16 |

The complete linear equality, the SAME bit bounds, and both branches remain
attached. In particular u4<=7 and u4!=4. This is a necessary correlated
restriction, not a claim that every point in the displayed ranges is realizable.

PI separately corroborated these bounded symbolic implications from the stated
equations. That assistance is not a whole-source review, enumeration, or native
acceptance.

## Propagation to a and the low fifth carries

The a backward quotient gives a4>=9. Since X=a4 mod10<=7, a4=9 is impossible.
Thus a4=X+10, 10<=a4<=17, and a4!=14. The same forward transitions give
a.low5=1, u.low5=0, and v.low5=v.high4.

This leaves the necessary a-fifth values10..13 or15..17. These equalities
refer to the same a chosen in the retained c -> b -> a -> u chain.

## Positive final fifth coefficient

The SAME q.high4=0 quotient gives Q+G<10. If Q<=8 then
r4=2Q+1+G>=1. If Q=9 then G=0 and r4=9. Hence r4>=1 in this full B0
history. No outgoing edge after r or incoming edge before c is assumed.

## Sharper nongrowing c -> b subarm

Under the additional conclusion-side conditions carry c LC=0 and b3=9,
the retained oldest-edge case data forces c.low4=0,c.high4=1. The retained
older-edge data simultaneously forces b.low4=0,b.high4=1. Cases with b3=14
contradict b3=9; the growing c case contradicts carry c LC=0. This is only
selection from the complete existing parent cases.

For a nongrowing cell with source X<=18, reflected next bit H<=1,
high4=1, low4=0, and output Y, the equations are

1=floor((X+H)/10),
Y=X mod10+(X+H) mod10.

At X=9 they give H=1,Y=9. At X>=10 they give Y+20=2X+H.
Thus Y<=17, and X<=17 sharpens this to Y<=15.

Apply that same symbolic lemma first to c -> b: b4<=17.
Apply it again to b -> a with that exact b4 bound: a4<=15.
Since a4=u4+10, u4<=5. Combined with the main range and excluded value4,
this subarm retains only u4 in0..3 or5, and a4 in10..13 or15.
The full growing c alternatives and every other original row remain available
in the whole parent.

## Source conservation and dependencies

The new source contains eight private lemmas: six small scalar implications,
one width transport lemma, and one selection of exact inherited fourth ports.
It adds two public predicates and one full23 theorem. Its sole direct import
is the frozen oldest-history consumer. All33 parent source-context records
remain literal; adding one record yields34 project nodes and50 project import
edges, plus the existing Foundation -> Std edge.

Thirteen ordered append spans reconstruct the new source from an empty new file.
Three exact audit replacements reconstruct the full23 audit from the parent's
audit. Three predicate replacements recover the immediate parent's complete
definition in reverse. Removing the sole appended context record recovers the
whole33-record context.

The first unfrozen audit-conservation descriptor used a broad namespace
substring whose inverse also matched the result predicate. The descriptor was
corrected to the exact qualified namespace span. The selected source and audit
bytes never changed.

Parent1cd9baf0 now has root's genuine independent58 PASS, receipt
a08e64d23d19264c583c443bea031901ca8e1744 (741282 bytes, SHA256
a6214594ac7b3dfc07bc757e092713001a59376e887956083ae9e3b6300dab2d). The complete receipt was read back
and authenticated separately. Its earlier parent pair5b0dd837 has VR independent43.
Neither upstream receipt is an independent review of this new fifth source. The historical head5 acc284 source remains
literal in this33-record context; the separately reviewed781322 repair is
recorded as an available unselected context successor. No original row is
promoted, native cohort changed, or existing source edited.

Native elaboration, replay, axiom-audit execution and performance are NOT_RUN.
No new census, finite lookup, original endpoint, opaque payload, ref, controller,
or admission action was used to construct this packet.
