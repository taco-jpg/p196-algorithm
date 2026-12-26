# Phase5 C: a second center gap

Status: new symbolic derivation and source construction; independent source review and
canonical native verification are pending. This does not alter the frozen63-file continuation.

Let x be the SAME selected first U-four, z=x+1 and w=x+2. The conditional
continuation assumes Q_z=9 and retains all three cases. Only its C/phase5 case is
used here: U_z=8 and phase5 imply

- (U_w,T_w,R_w,Q_w)=(9,9,9,0);
- at w+1, actual low carries (U,T,R)=(0,1,1), reflected carries=(1,0,1);
- E_w=6, E.low(w+1)=0, E.back(w)=0;
- A_w=3+9*chi and A.low(w+1)=chi for the actual chi=A.back(w).

Both chi=0 and chi=1 remain. No A value is selected or excluded by this argument.
The complete ordinary Q ports at w come from the continuation's derived prefix
result, and the original Q-growth/two-NG clock retains W-small everywhere.

The existing separately owned center-gap result supplies z<A/2, hence w<=A/2.
It suffices to exclude equality w=A/2. There are exactly two width parities.

## A=2w

L=A+2=2w+2, so L-(w+1)=w+1. The SAME U carry is therefore both the retained
reflected1 and the retained low0. This contradiction uses only the actual cuts.

## A=2w+1

Put v=w+1. Then E=2v, L=2v+1. The E central pair is6/6 by actual reflection,
and E.low(v)=0. Accepted even_center_overflow gives U_v=12. The three accepted
odd_center_no_overflow equations, with actual lows at v equal0,1,1, give

| Row at v | Value | Actual low carry at v |
|---|---:|---:|
| U | 12 | 0 |
| T | 4 | 1 |
| R | 10 | 1 |
| Q | 2 | 0 |

The Q low0 follows from Q_w=0 and the retained ordinary lowQ_w=1. The SAME
Q reflection gives Q_(v+1)=Q_w=0, and the low recurrence gives lowQ_(v+1)=0.
Accepted odd_center_overflow for the actual Q growth therefore yields S_v=2.
The new S width is L+1=2v+2, so its central pair is2/2.

At the adjacent w, ordinary Q ports and the actual growth column equation give
S_w=10. Thus S.low(v)=1, S.low(v+1)=0, S.low(v+2)=0. The actual S nongrowth
equation at w then gives Z_w=0, using S.back(w)=1. The retained Z.low(w)=1
implies Z.low(v)=0. The two even-pair emissions give

| Row at v | Value | Actual low at v | Right-center low |
|---|---:|---:|---:|
| S | 2 | 1 | 0 |
| Z | 5 | 0 | 0 |
| W | 10 | — | — |

This contradicts the original W-small at v. All entries are consequences of the
SAME rows and their actual carry recurrences, not free scalar bits.

## Precise prospective consequence

The exact-profile Foundation-only core concludes w<A/2 from w<=A/2 and the
retained C/phase5 profile, original clocks, actual E-to-U agreement, and W-small.
A thin actual consumer can attach it under the existing conclusion-side guards
Q_z=9, U_z=8 and phase5, preserving the whole parent and the SAME x/r.
It would strengthen this arm to x+2<(E-1)/2. Every other arm and phase alias stays.

## Existing accepted results and overlap boundary

Issue505 was read with44 comments, issue update2026-12-25T23:58:53Z. R126's
width21 six-ancestor frame and W20's fixed cap are separate. The accepted ordinary
exit-center endpoint leaves q_i=0 as its explicit exceptional alternative; the
current forced Q_w=0 therefore needs the additional SAME incoming E data above.
The mirrored exit theorem has different actual ports. QNine's fixed13/14/15/16
incoming exclusion does not match this parameterized state. GrowingBoundary's
source coefficient9 premise does not apply to E_w=6 or A_w=3/12. No accepted proof
is rebuilt, no new census is performed, and no global branch exclusion is claimed.
