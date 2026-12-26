# SAME strict-U3 successor

## V2 proof repair after original attempt1

The original cc5d source compiled with four local-let alias errors at lines
636-639, after 31.799439622 seconds, with exit1 and no object/replay/audit
credit. Its exact source, constructor fragments, author report, compile log,
compile receipt and Root result are preserved under `history/`.

V2 changes only those four proof spans. Typed hAtU/hAtT/hAtR/hAtE facts first
express the existing p+1/expanded-row equalities at the definitionally equal
j/T/R coordinates; the original value rewrites then use those facts. Every
public type, private proof and the complete full3 audit is unchanged.
`REPAIR.json` gives the exact forward/inverse replacements. No new native
attempt was run by this author.

## Scope and source status

`OneLowTwoBackThreeAdvance` imports only `OneLowTwoBackEightDeparture`.
Its public point, physical advance, and selected advance have 15, 24, and 32
arguments. The selected advance keeps the exact 32-argument parent contract
and returns the whole `EightSelectedProgress` before its new conditional
conclusion. This source has not been compiled or admitted. Root reported
native three-stage success for the unchanged EightDeparture parent; custody
and formal acceptance remain Root-owned.

Write `T = nextColumns u L`, `R = nextColumns T L`, and
`Q = nextColumns R L`. The strict U3 column is `p=i+1`; this advance reaches
`j=p+1`. All inner and outgoing carries refer to these same rows.

## Exact six-row point

At `j`, the incoming lows are `001` and reflected carries are `010`.
Let `(eta,theta,phi)` be the actual reflected carries at `L-(j+1)`.

| U | T | R | Q | eta theta phi | outgoing lows | SAME E |
|---:|---:|---:|---:|:---:|:---:|:---|
| 4 | 9 | 9 | 9 | 110 | 001 | 1 or 10 |
| 6 | 12 | 4 | 9 | 000 | 010 | 3 or 12 |
| 7 | 14 | 9 | 9 | 010 | 011 | 4 or 13 |
| 6 | 12 | 4 | 10 | 001 | 010 | 3 or 12 |
| 6 | 12 | 5 | 11 | 010 | 010 | 3 or 12 |
| 6 | 13 | 6 | 14 | 101 | 010 | 3 or 12 |

U-back0 gives `U+eta<=9`, hence `T=2*U+eta`. T-back1 gives
`9<=T<=18`. If T=9, theta=1 and R=9; R-back0 forces phi=0 and
the first row follows. Otherwise `R+20=2*T+theta`. R=9 yields the
third row. For R<=8, `Q=2*R+1+phi`; the four-value Q cover then gives
the other four rows. The checker evaluates only these six supplied rows;
there is no enumeration or assignment search.

## Derived room and E correlation

The exact parent point at p, together with Q_p=9, gives U_p3/T_p6/R_p14
and the above incoming ports at j. In particular T has low0/back1 at j.
The literal `room_from_zero_low_one_back` helper shows `j+1<L`: at the
last index its forward carry and reflected carry would disagree. Since
L=E+1, this derives j<E without a new room premise.

The SAME matched predecessor is `E_p=3+9*Eback_p` with its next low
equal to Eback_p. The unchanged `matched_e_step` gives
`E_j=(U_j-3)+9*Eback_j`, with matched outgoing low/back. All E aliases
in the table are therefore correlated actual rows, not freely selected bits.

## Strict U6 boundary and original history

The U6/Q9 row has outgoing low010/back000. At its following index,
the point equations and original Q cover force U<=1. The two possible
digit-nine wraps each give Q18 and are excluded explicitly.

If this following index were inside E, growing the SAME E3/12 predecessor
would give U>=2. Thus the generic conclusion is the genuine boundary
`j+1=selected=E`, with U1/T2/R5/Q10. This boundary is retained in full.

If the already-held original history supplies u1=7, admissibility reflects
u_j onto u1 at this boundary, because `L-1-j=1`. This contradicts U_j6.
The theorem adds only the conclusion-side implication `u 1=7 -> u j!=6`;
it does not add u1=7 to the public premise list. The exact cc808 context
already retains u0=1 and u1=7 in this branch.

## Selected witness and remaining obligation

The same selected prefix supplies Q9 strictly before selected; the same
selected certificate supplies Q10/11/14 at equality. The result preserves
all original current/next equality alternatives, derives j<=selected and
the one-step rank decrease `selected-j < selected-p`, and introduces no
replacement existential witness.

Under the original u1=7 history, the remaining strict states are:

* U4/T9/R9/Q9, next low001/back110, SAME E1/10.
* U7/T14/R9/Q9, next low011/back010, SAME E4/13.

Their continuation is a separate obligation. This packet claims no
unconditional recurrence, no upper distance bound for those arms, and no
actual196 conclusion. The original n and ordered paired history stay in
the caller; this small theorem does not replace them.

## Reproduction

Run `python check_source.py` in the extracted complete packet. It rebuilds
source, metadata and all three fully expanded audit examples, compares
all exact inputs and helper copies, checks the reversible point adapter,
and verifies the six supplied rows. It does not run Lean or a provider.
