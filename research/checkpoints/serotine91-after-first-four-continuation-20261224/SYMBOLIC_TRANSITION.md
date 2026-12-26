# Conditional continuation after the selected first-four disruption

Status: symbolic derivation, not a Lean/native result. No inverse/orbit query,
free-bit search, or global-realization claim is involved. The three starting
states below are projections of the already reviewed seven-arm profile.

## Exact source boundary and ownership

The immutable generic AfterFirstFour source is owner
`1a3f246321716627fc2552ee27a112c9f06c51cf`,
`research/checkpoints/serotine91-after-first-four-20261224`, source
24960 / `5f6c2678bee2d50483bb71b7298109587eb9bc8e8619097fa3c6144d8550142c`.
The actual selected-x attachment is now owner
`2ad3c70995b29115d96f1f26462af6ad9b896bf8`,
`research/checkpoints/serotine91-actual-after-first-four-20261224`, source
19014 / `f825f1a4d88020acf874fa1d798689bd0e88958478291f3c3fb8c03b3e8df417`.
Its full1 audit is 23029 /
`4133f594f00b4ca950d8a252a3e66362b6053139dfda0aa561199618cf9f2af2`.
Independent Support PASS77+16 is blob
`2bdac11a81cc44c0d16269eb0661d0a1c99bc752`.

Root owns the distinct center-gap proof and phase4 GrowingBoundary transport.
This note uses neither. OrdinaryNinePrefix supplies the next Q profile; its
proof is reused rather than reconstructed. The original same x/r, A/E/U,
growth and nongrowth transitions, phase aliases and all actual cuts remain.

## Indices and physical equations

Write j=x for the selected first U-four, z=j+1 and w=z+1. For a row p of
width N, let ell_p(v)=carry p v and b_p(v)=carry p (N-v). Every displayed
bit is this actual carry. Put T=nextColumns U L, R=nextColumns T L,
Q=nextColumns R L. At w write eta=b_U(w+1), theta=b_T(w+1), phi=b_R(w+1),
and chi=b_A(w). The reflected recurrence is

    b_p(w) = (p_w + b_p(w+1))/10.

For a nongrowing row, with c_p=ell_p(w+1),

    next(p)_w + 10*(c_p+b_p(w)) = 2*p_w+ell_p(w)+b_p(w+1),
    c_p = (p_w+ell_p(w))/10.

For the growing A->E and E->U rows:

    E_w + 10*b_A(z) = output A w + A_z + b_A(w),
    U_w + 10*b_E(z) = output E w + E_z + b_E(w).

The Q-cover at w is not an extra actual premise. The retained profile gives
OrdinaryNinePorts Q L z. Under Q_z=9, apply the existing finite-prefix theorem
with i=z,n=1 to obtain the full OrdinaryNineStepProfile at w, hence
Q_w in {0,1,2,4,9}. Original selected-center room j<A/2 and A>=28 already
give w<A (therefore w<E and w<L); no strict center-gap theorem is needed.

## Three starting states

Only the following three of the seven original arms have Q_z=9.

| Name | (U_z,T_z,R_z,Q_z) | (ell_U(w),ell_T(w),ell_R(w)) | (b_U(w),b_T(w),b_R(w)) |
|---|---|---|---|
| A | (4,9,9,9) | (0,0,0) | (1,1,1) |
| B | (7,14,9,9) | (0,1,0) | (0,1,1) |
| C | (8,17,14,9) | (0,1,1) | (1,0,1) |

Every other original arm is retained by the complete parent conclusion and
already has Q_z in {0,1,2,4}. The new conclusion is conditional on Q_z=9.

## State A: U_z=4

Here E_z=9, ell_E(w)=1, b_E(z)=b_E(w)=0, hence

    U_w = (E_w+1)%10 + 9,     E_w<=9.

Let v=U_w. The U reflected equation gives v>=9. At v=9 it forces eta=1;
the successive T/R reflected equations force theta=phi=1, giving the first
line below. If v>=10, T_w=2*(v-10)+eta. The condition b_T(w)=1 gives
T_w>=9. T_w=9 gives v=14. Otherwise R_w=2*T_w+theta-20, and b_R(w)=1
gives R_w>=9. R_w=9 gives v=17,eta=0. For R_w>=10, use
Q_w=2*R_w+phi-20 and the exact ordinary cover. This gives the remaining
five lines, with no independent choice of a carry.

| (U_w,T_w,R_w,Q_w) | (eta,theta,phi) | (ell_U(w+1),ell_T(w+1),ell_R(w+1)) | E_w |
|---|---|---|---|
| (9,9,9,9) | (1,1,1) | (0,0,0) | 9 |
| (14,9,9,9) | (1,1,1) | (1,0,0) | 4 |
| (17,14,9,9) | (0,1,1) | (1,1,0) | 7 |
| (17,15,10,0) | (1,0,0) | (1,1,1) | 7 |
| (17,15,10,1) | (1,0,1) | (1,1,1) | 7 |
| (17,15,11,2) | (1,1,0) | (1,1,1) | 7 |
| (18,16,12,4) | (0,0,0) | (1,1,1) | 8 |
| (18,17,14,9) | (1,0,1) | (1,1,1) | 8 |

For E_w=9, ell_E(w+1)=1 and b_E(w+1)=0. For E_w=4/7/8,
ell_E(w+1)=0, while its reflected next bit remains actual and unforced.

The SAME A profile is essential. Phase4 gives A_z=9, ell_A(w)=0,
b_A(z)=b_A(w)=1. Thus E_w=A_w%10 and the reflected equation selects
A_w=U_w. Its low next bit is floor(A_w/10); A_w=9 also forces b_A(w+1)=1.

In phase5, the parent permits A_z=0 or A_z=9, and neither is discarded:

* A_z=0 has ell_A(w)=b_A(z)=0. It gives E_w=A_w%10+chi.
* A_z=9 has ell_A(w)=b_A(z)=chi=1. It gives E_w=(A_w+1)%10.

In both cases A_w=E_w+9*chi and ell_A(w+1)=chi. The second case additionally
retains chi=1. For E_w=9,chi=0, A_w=9 and b_A(w+1)=0; for chi=1,
A_w=18 and no unsupported constraint on its inner bit is added. In
particular the A_w=18 alternative must not be silently lost.

## State B: U_z=7,T_z=14

Here b_U(w)=0, so v=U_w<=9 and ell_U(w+1)=0. Thus T_w=2*v+eta.
The reflected T condition gives T_w>=9. T_w=9 would give R_w=0,
contradicting b_R(w)=1. Therefore

    R_w=2*T_w+1+theta-20,     R_w>=9.

T_w=14 gives R_w=9/10. T_w=15 gives R_w=11/12. T_w=16 gives
R_w=13/14, of which only R_w=14,phi=1 meets the Q cover. T_w>=17
makes Q_w>9. The exact correlated table is:

| (U_w,T_w,R_w,Q_w) | (eta,theta,phi) | next lows |
|---|---|---|
| (7,14,9,9) | (0,0,1) | (0,1,0) |
| (7,14,10,0) | (0,1,0) | (0,1,1) |
| (7,14,10,1) | (0,1,1) | (0,1,1) |
| (7,15,11,2) | (1,0,0) | (0,1,1) |
| (7,15,12,4) | (1,1,0) | (0,1,1) |
| (8,16,14,9) | (0,1,1) | (0,1,1) |

Both E_z alternatives (2 with low0/back0, or11 with low1/back1) give
E_w=5/14 when U_w=7, and E_w=6/15 when U_w=8. The SAME A row removes
the high alternatives: phase4 A_z=12 gives E_w<=12; phase5 A_z=2/11
also gives E_w<=12. Therefore E_w=U_w-2 is exactly5/6,
b_E(w)=ell_E(w+1)=0.

The retained A classifications are:

* phase4: A_w=E_w-3+9*chi, namely2/11 or3/12;
* phase5: A_w=E_w-2+9*chi, namely3/12 or4/13.

In both cases ell_A(w+1)=chi. This combines both phase5 predecessor
aliases A_z=2 and A_z=11 without replacing their actual carry.

## State C: U_z=8,T_z=17

Here b_U(w)=1 and ell_U(w)=0. At v=9, eta=1,T_w=9; b_T(w)=0
forces theta=0, then R_w=9 and b_R(w)=1 forces phi=1, so Q_w=0.
For v>=10, T_w=2*(v-10)+eta<=9. If T_w=9, v=14 and Q_w=0;
the incoming E bound U_w<=13 removes this branch. For T_w<=8,

    R_w=2*T_w+1+theta,     Q_w=2*R_w+1+phi-20.

The reflected R condition and exact Q cover leave T_w=4/5/6,
hence v=12/13. The outgoing candidates are:

| (U_w,T_w,R_w,Q_w) | (eta,theta,phi) | next lows |
|---|---|---|
| (9,9,9,0) | (1,0,1) | (0,1,1) |
| (12,4,9,0) | (0,0,1) | (1,0,1) |
| (12,4,10,1) | (0,1,0) | (1,0,1) |
| (12,4,10,2) | (0,1,1) | (1,0,1) |
| (12,5,11,4) | (1,0,1) | (1,0,1) |
| (13,6,14,9) | (0,1,0) | (1,0,1) |

### Phase4

E_z=3,A_z=13, so E_w<=13. The incoming equations give:

* U_w=9 => E_w=6, b_E(w)=0, ell_E(w+1)=0;
* U_w=12 => E_w=9, b_E(w)=b_E(w+1)=0, ell_E(w+1)=0;
* U_w=13 => E_w=9, b_E(w)=b_E(w+1)=1, ell_E(w+1)=0.

The rejected E_w=15/18 alternatives exceed the SAME A-derived bound.
Furthermore A_w=E_w-4+9*chi: A_w=2/11 if E_w=6, and A_w=5/14
if E_w=9. In both cases ell_A(w+1)=chi. All six outgoing lines remain
conditional possibilities; no realization is asserted.

### Phase5: concrete new obstruction to continued Q-nine

E_z=12, with A_z=3 (low0/back0) or12 (low1/back1). The growth equation
gives E_w<=13. But U_w=12 would require E_w=18, and U_w=13 is already
impossible in the E_z=12 equation. Thus only

    (U_w,T_w,R_w,Q_w) = (9,9,9,0),
    (eta,theta,phi) = (1,0,1),
    (next U/T/R lows) = (0,1,1),
    E_w=6, b_E(w)=ell_E(w+1)=0,
    A_w=3+9*chi, ell_A(w+1)=chi

survives. This forces a genuine ordinary Q exit at w, without a future
premise beyond the original actual theorem. In particular Q_w=9 excludes
this phase5 state C.

## Proposed formal boundary

Preserve the complete actual AfterFirstFour parent and its exact selected
x/r. Under Q_(x+1)=9, derive the existing full OrdinaryNinePorts and
OrdinaryNineStepProfile at x+2, then the above three conditional profiles
with all actual A/E/U/T/R carry identities. Use private small-context
scalar lemmas for the three nongrowth balances and separate incoming
arithmetic lemmas. The public theorem does not quantify free replacement
bits, add a Q-cover premise, claim a periodic invariant, or exclude the
remaining phase4 states. No induction or global termination claim follows
from this one-column result.
