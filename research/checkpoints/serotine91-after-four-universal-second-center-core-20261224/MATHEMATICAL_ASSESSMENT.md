# Universal second center gap from the retained continuation profiles

Status: bounded symbolic derivation, not a Lean/native acceptance. The only
finite substitution checks use the twenty rows already present in the frozen
continuation. There is no new inverse query, orbit evaluation, or free-bit
assignment enumeration.

## Statement and unchanged data

Keep the same selected first-four index `x`, put `z=x+1`, `w=x+2`, and retain
the original canonical A/E/U rows. The existing first gap gives `z<A/2`, so
`w≤A/2`. The current question is whether equality can remain in any of the
twenty correlated rows under the same conclusion-side condition `Q_z=9`.

Write `ell_p(i)=carry p i` and `b_p(i)=carry p (width_p-i)`. All are actual
cuts of the same supplied rows. The widths are `E=A+1`, `L=E+1`. E grows to
U; U,T,R have three nongrowth transitions to Q; Q grows to S and S,Z have
two nongrowth transitions to W. The inherited theorem supplies W-small.
At w it already supplies the full ordinary-Q ports and full step profile.

The proposed universal conclusion is `w<A/2`. No phase alias is removed.
The A-row equations are not replaced: their previously proved consequences
are exactly the E profiles used below. In particular the A=18 phase-five
alias and all paired A-coordinate alternatives remain in the retained parent.

## The only incoming projection used in the classification

The following mapping is literal from the public incoming profiles. Its
second value is the actual `ell_E(w+1)`.

| Starting family at z | U_w | (E_w, ell_E(w+1)) |
|---|---|---|
| Four | 9 | (9,1) |
| Four | 14 | (4,0) |
| Four | 17 | (7,0) |
| Four | 18 | (8,0) |
| Seven | 7 | (5,0) |
| Seven | 8 | (6,0) |
| Eight | 9 | (6,0) |
| Eight | 12 or13 | (9,0) |

These relations hold for every phase alias allowed in the original profile.
The phase-five Eight branch already forces its first row, but the argument
also checks the other five rows as allowed phase-four possibilities.

## Even A: equality identifies actual cuts

Assume `A=2w`, hence `L=2w+2`. Then

`L-(w+1)=w+1`.

For each of U,T,R, the retained reflected cut at w+1 must therefore equal
the retained low cut at w+1. Seventeen of the twenty supplied rows violate
one or more of these equalities. The exact three rows that survive are:

| Supplied row | (U_w,T_w,R_w,Q_w) | Common U/T/R cuts |
|---|---|---|
| Seven3 | (7,14,10,1) | (0,1,1) |
| Seven6 | (8,16,14,9) | (0,1,1) |
| Eight5 | (12,5,11,4) | (1,0,1) |

For Q_w=1 or4, reuse the accepted public endpoint
`Q1127161716NineExitCenter.ordinary_nine_exit_center_restriction` on this
same Q, L, w and the retained ordinary ports, clocks and W-small. Its
conclusion is `Q_w=0 or 2w+3≤L`, contradicting `L=2w+2` and the nonzero
value. No accepted center proof is reconstructed.

For Q_w=9, the retained ordinary step profile already gives
`ell_Q(w+1)=1` and `b_Q(w+1)=0`. The same index equality directly
contradicts these two cuts. No new Q-nine propagation is needed.

## Odd A: exact center formulas

Assume `A=2w+1`, put `v=w+1`. Then `E=2v` and `L=2v+1`.
The admissible E row has equal central coefficients `E_v=E_w`. Its actual
growth, followed by the three actual odd-width nongrowths, gives

```
U_v = 2*((E_w + ell_E(v)) % 10)
T_v = 2*((U_v + ell_U(v)) % 10)
R_v = 2*((T_v + ell_T(v)) % 10)
Q_v = 2*((R_v + ell_R(v)) % 10).
```

For each p in U,T,R, `L-v=v+1`, hence

`b_p(v) = (p_v + ell_p(v))/10`.

Substitution of the already supplied correlated row and E mapping rejects
seventeen rows by an actual center-carry mismatch. The complete per-row
values and mismatches are in `PER_ROW_TABLE.md` and
`SUPPLIED_CENTER_SUBSTITUTIONS.json`. Exactly three survive these U/T/R
checks:

| Supplied row | Values at w | (E_w,ell_E(v)) | Forced U_v,T_v,R_v,Q_v |
|---|---|---|---|
| Four6 | (17,15,11,2) | (7,0) | (14,10,2,6) |
| Seven4 | (7,15,11,2) | (5,0) | (10,0,2,6) |
| Eight1 | (9,9,9,0) | (6,0) | (12,4,10,2) |

The Eight1 row has the full21-clause profile of the newly reviewed phase5 C
core. Its physical theorem does not assume a phase; therefore it applies
also when the same tuple arises from the phase-four alias. Reuse the core
directly. Its proof is not repeated in this assessment.

## One new Q2 center obstruction covers both remaining rows

Both other rows have `Q_w=2` and `Q_v=6`. The ordinary ports give
`Q_(w-1)=9`, `ell_Q(w)=1`, `b_Q(w)=b_Q(w-1)=0`, and `ell_S(w)=0`.
The point profile at w gives `b_Z(v)=0` because Q_w=2.

The actual low recurrence yields `ell_Q(v)=0` and
`ell_Q(v+1)=0`. Reflection in the odd Q width gives `Q_(v+1)=2`.
The exact odd-growth center identity therefore gives the central S pair
`S_v=S_(v+1)=6+2=8`, with S width `L+1=2v+2`.

At w, the same growth column equation and the retained ordinary ports give
`S_w=12`. Consequently `ell_S(v)=1`, then `ell_S(v+1)=0`.
The exact even-pair nongrowth emission is now

`Z_v=(8+1)%10+(8+0)%10=17`.

Since Z is admissible and v is in range, its reflected carry equation is

`b_Z(v)=(Z_v+b_Z(v+1))/10`.

With Z_v=17 the right side is at least1, contradicting the retained
`b_Z(v)=0`. This proof does not need to choose any unknown inner carry.
The saved deterministic arithmetic also records the stronger downstream
central W value15, but the zero reflected Z cut already closes the case.

## Result and proposed formal decomposition

Every actual equality case `w=A/2` is contradicted. Beyond the already
reviewed Eight1 core, the nineteen other supplied rows are covered by
sixteen direct-cut rejections plus three accepted Q-center cases in the
even parity, and seventeen direct-carry rejections plus the shared Q2
obstruction in the odd parity. No branch is labeled realizable.

A small standalone universal core can import accepted Foundation and
OrdinaryExitCenter, plus the new reviewed C core. Its public profile should
contain only the literal correlated outgoing rows and the stated SAME E
projection; its public carries stay actual. Private scalar classification
may destruct the existing row disjunctions. The one new physical helper is
the Q2/Q-center6 obstruction above. The selected actual consumer then keeps
the full parent and supplies these profiles, existing room and W-small.

The complete first-gap and C-center arguments remain reused dependencies.
No induction, blanket orbit exclusion, realization, or global P196 result
is asserted.
